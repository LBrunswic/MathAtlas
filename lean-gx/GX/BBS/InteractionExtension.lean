import GX.BBS.CollisionCauchy
import GX.BBS.SurgeryExample
import GX.Lorentz.CauchyGloballyHyperbolic

/-!
# BBS § 6.5: a spacetime with interactions, extended after a Cauchy surface that is after all of them, and before one that is before all of them

Target `T-bbs-s6-max-glue` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; `papers/bbs/NOTES-3+1.md` N75 § 2), towards the second paragraph of `bbsrem:uniqueness_maximal_globally_hyperbolic` (`papers/bbs/legacy/labeled/colI_v1.tex` l.2773–2779). No label is marked. `l.` is a line of that file. 0 `sorry`, standard axioms only.

> However, the uniqueness of the maximal globally hyperbolic extension holds in the case of interactions, if one stipulates than no new interactions can be introduced. The point is to consider the maximal extension in the future of a Cauchy surface in the future of all interactions, and the maximal extension in the past of a Cauchy surface contained in the past of all interactions. (l.2773–2779)

`M` has a structure `A`, with interactions; `S` is a Cauchy surface of it; `U ⊇ S` is an open part with particles only that no causal curve towards the future leaves; `f : U → N` is a Cauchy embedding in a spacetime with particles only. `X = M ∪_U N⁺`, `N⁺ = f(U) ∪ I⁺(f(S))`. The side is a `b : Bool`: `true` for the future, `false` for the past, where « leaves », `I⁺`, « after » are read backwards. The theorems of sections 3 to 10 hold for the two values; the instances with an interaction are for `true`.

## Main declarations

* **The data** `IsExtensionData b A S Q j C B D f`; the part `U` is any structure `Q` with an isometric embedding `j` in `A`. `IsExtensionData.of` gives them from what the text gives.
* **The spacetime** `IsExtensionData.Space`, its structure `str`, `fromM`, `fromN`. `IsExtension`, proved by `isExtension`: `X` is Hausdorff (`t2Space`); `M` and `N⁺` embed isometrically, agree on `U` and nowhere else, and cover `X`; the interactions of `X` are those of `M`; `S` is a Cauchy surface of `X`; `X` is a singular AdS spacetime if `M` is one, second countable if `M` is. `isCauchySurfaceV_image`: every Cauchy surface of `M` with no point after `S`, except on `S`, is one of `X`.
* **What is reached from `S` is closed** `isClosed_reached`, when the interactions are isolated, between particles, and `M` has `HasClause`, which the text does not state: SCOPE (c). `side_near`: near a point off `S` all is on one side of `S`.
* **The part `U`** `isCauchySurfaceV_part`: that `S` is a Cauchy surface of `U` follows.
* **The two sides** `other`: the extension after `S` keeps the data of an extension before `S'`, `S'` before `S`. `isExtension_both`.
* **With maximal extensions** `exists_data_maximal`, one side; `exists_extension_both`, the construction of l.2775–2777: `S₁` before `S₂`, compact; `N₁`, `N₂` maximal extensions of `(U₁, S₁)`, `(U₂, S₂)`; `X = N₁⁻ ∪ M ∪ N₂⁺`.
* **Instances** `exists_extension_of_collision`: every globally hyperbolic `M₁` with particles only, every point `p` of a particle of angle `< 2π`; `M` has an interaction in the place of `p`, `N = M₁`, and `X` has a point that is not in `M`. `instance_extension`: `M₁ = ℝ × HypPlaneCone θ`. `instance_extension_compact`: `S` compact, `N` maximal. `instance_both_hypotheses`: the hypotheses of `exists_extension_both`, with no interaction.
* **Tools** `mem_of_later`, `inextendible_first`: curves of a union of two open parts, the second after the first. `curveOver_concat`: causal curves are joined at a point that is not an interaction. `isCurveV_of_isIso`. `isCauchySurfaceOn_of_convex`: a Cauchy surface of `M` is one of a causally convex open part, for every Causality.

## The proof

*Hausdorff.* If `uₙ → x ∈ M ∖ U` and `f(uₙ) → y ∈ N⁺ ∖ f(U)`, then `y ∈ I⁺(f(S))`, open, and `f(U)` is causally convex, so `uₙ` is reached from `S`; that set is closed and in `U`: so `x ∈ U`.
*Curves.* If `y ∈ N⁺` is before a point of `f(U)`, it is in `f(U)`, by convexity: a causal curve of `X` is in `M` first and does not come back. So `S` is acausal in `X`. Let a curve be inextendible in `X`. If it is once in `M`, its part in `M` is inextendible in `M`: an end point in `M` would be the point where it leaves `M`, and a point before it would be joined to it at a point of `U`. If it is never in `M`, it is in `I⁺(f(S))`, and goes on in the past in `f(S) ∪ I⁺(f(S)) ⊆ N⁺`.
*Closed.* A causal curve that does not meet `S` stays on one side of it. Near a point of a particle, or a regular point, all points are before a common one. An interaction has a small ball that, without its centre, is connected, and a causal curve through the interaction enters it.

## Hypothesis checklist

| the target | here |
|---|---|
| `M` Hausdorff, `S` a Cauchy surface | ✓ `T2Space`, `IsCauchySurfaceV A S`; `S` not empty |
| `U ⊇ S` open, a future set, a particle structure | ✓ `subset`, `stay`; the particles follow from `embedding` |
| `S` a Cauchy surface of `U` | ✓ in `embedding`; not asked in `IsExtensionData.of` |
| `J⁺(S)` closed | ✓ `closed`; not asked in `IsExtensionData.of`, where `HasIsolatedInteractions`, `HasClause`, a 3-manifold, second countable, are |
| `N` Hausdorff, second countable, particles only | ✓ |

## SCOPE (disclosed)

* **(a) That `X` is the greatest** extension with no new interaction, hence the maximal one and unique, is proved in `GX.InteractionMaximal`, for `M` with `HasClause`, and in `GX.InteractionClauseCauchy` without it. Here no Cauchy embedding is defined for spacetimes with interactions.
* **(b) The parts `U`** are given. That a Cauchy surface after all the interactions has such a neighbourhood is `GX.InteractionMaximal.exists_part`, for `M` with `HasClause`; in the instances it is there. Conversely, with `HasClause`, `U` puts every interaction before `S` and not on it (`before_or_after`, `stay`).
* **(c) `HasClause`**: every causal curve that is only continuous at an interaction has there the clause of record (DEC-269 (c)). It holds in the spacetimes of `GX.CollisionCauchy` and with no interaction. It serves for `closed` and for `S` in `U`; `isExtension` does not ask it, but `IsExtensionData.of`, `exists_data_maximal` and `exists_extension_both` do, with `HasIsolatedInteractions`. It follows from the existence of a Cauchy surface, the singular lines near the interactions being particles: `GX.InteractionClauseCauchy.hasClause_of_near`.
* **(d) No instance of `exists_extension_both`** has an interaction. `GX.InteractionMaximal.instance_maximal` has an interaction with a Cauchy surface before it and one after it, not compact; for `GX.CollisionCauchy`: T-bbs-s6-max-instance.
* **(e)** « Space-like surface » is that of `IsCauchySurfaceV`: `C¹` off the lines.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin, through the strict imports. The proof of `exists_collision_future` is the first part of that of `GX.CollisionCauchy.exists_two_extensions`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open GX.SingularChartStructure GX.CollisionCauchy

namespace GX.InteractionExtension

/-! ## 1. Classes of curves, and the two directions of time -/

section Classes

variable {M : Type*}

/-- The class `Γ` with the time reversed. -/
def rev (Γ : (ℝ → M) → Prop) : (ℝ → M) → Prop := fun γ => Γ fun t => γ (1 - t)

/-- The class `Γ` read towards the future (`true`) or towards the past (`false`). -/
def dir (b : Bool) (Γ : (ℝ → M) → Prop) : (ℝ → M) → Prop := cond b Γ (rev Γ)

/-- A Causality read towards the future (`true`) or towards the past (`false`). -/
def dirC [TopologicalSpace M] (b : Bool) (D : Causal.Causality M) : Causal.Causality M := cond b D D.dual

theorem rev_rev (Γ : (ℝ → M) → Prop) : rev (rev Γ) = Γ := by
  funext γ; unfold rev; simp

variable {Γ : (ℝ → M) → Prop} {I J : Set ℝ} {c c' : ℝ → M}

theorem curveOver_mono (h : CurveOver Γ I c) (hJ : J ⊆ I) (hn : J.Nonempty) (ho : J.OrdConnected) : CurveOver Γ J c :=
  ⟨hn, ho, fun a ha b hb hab => h.2.2 a (hJ ha) b (hJ hb) hab⟩

theorem curveOver_shift (h : CurveOver Γ I c) (k : ℝ) : CurveOver Γ {u | u + k ∈ I} fun u => c (u + k) := by
  obtain ⟨⟨t, ht⟩, h2, h3⟩ := h
  refine ⟨⟨t - k, by simpa using ht⟩, ⟨fun x hx y hy z hz => h2.out hx hy ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩, fun a ha b hb hab => ?_⟩
  have e : (fun r => c (a + (b - a) * r + k)) = fun r => c (a + k + (b + k - (a + k)) * r) := by funext r; congr 1; ring
  rw [e]; exact h3 _ ha _ hb (by linarith)

theorem curveOver_neg (h : CurveOver Γ I c) : CurveOver (rev Γ) (-I) fun t => c (-t) := by
  obtain ⟨⟨t, ht⟩, h2, h3⟩ := h
  refine ⟨⟨-t, by simpa using ht⟩, ⟨fun x hx y hy z hz => h2.out hy hx ⟨by linarith [hz.2], by linarith [hz.1]⟩⟩, fun a ha b hb hab => ?_⟩
  have e : (fun t => (fun r => c (-(a + (b - a) * r))) (1 - t)) = fun r => c (-b + (-a - -b) * r) := by funext r; show c _ = c _; congr 1; ring
  show Γ _
  rw [e]; exact h3 _ hb _ ha (by linarith)

/-- An inextendible curve is inextendible for the reversed class, run backwards. -/
theorem inextendible_neg (h : IsInextendibleFor Γ I c) : IsInextendibleFor (rev Γ) (-I) fun t => c (-t) := by
  refine ⟨curveOver_neg h.1, ?_⟩
  rintro ⟨I', c', h1, ⟨φ, p1, p2, p3, p4⟩, t', ht', h3⟩
  have hneg : ∀ {t : ℝ}, t ∈ I → -t ∈ -I := fun ht => by simpa using ht
  have h1' := curveOver_neg h1
  rw [rev_rev] at h1'
  refine h.2 ⟨-I', fun t => c' (-t), h1', ⟨fun t => -φ (-t), fun s hs s' hs' h => neg_lt_neg (p1 (hneg hs') (hneg hs) (neg_lt_neg h)),
    fun s hs => by show -(-φ (-s)) ∈ I'; rw [neg_neg]; exact p2 (hneg hs), ⟨?_⟩, fun t ht => ?_⟩, -t', by simpa using ht', fun t ht => ?_⟩
  · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ z hz
    obtain ⟨w, hw, hwz⟩ := p3.out (mem_image_of_mem φ (hneg hs₂)) (mem_image_of_mem φ (hneg hs₁))
      (⟨by linarith [hz.2], by linarith [hz.1]⟩ : -z ∈ Icc (φ (-s₂)) (φ (-s₁)))
    exact ⟨-w, hw, by show -φ (-(-w)) = z; rw [neg_neg, hwz, neg_neg]⟩
  · show c' (-(-φ (-t))) = c t
    rw [neg_neg, p4 (-t) (hneg ht)]; show c (- -t) = c t; rw [neg_neg]
  · have := h3 (-t) (hneg ht)
    simpa using this

theorem image_neg (c : ℝ → M) (I : Set ℝ) : (fun t => c (-t)) '' (-I) = c '' I := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨-t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨-t, by simpa using ht, by simp⟩

/-- A set met by every inextendible curve of `Γ` is met by those of `dir b Γ`, and conversely. -/
theorem meets_dir {S : Set M} (b : Bool) : (∀ I c, IsInextendibleFor Γ I c → (c '' I ∩ S).Nonempty) ↔ ∀ I c, IsInextendibleFor (dir b Γ) I c → (c '' I ∩ S).Nonempty := by
  cases b
  · refine ⟨fun h I c hc => ?_, fun h I c hc => ?_⟩
    · have h1 := inextendible_neg (Γ := rev Γ) hc
      rw [rev_rev] at h1
      have := h _ _ h1
      rwa [image_neg] at this
    · have := h _ _ (inextendible_neg hc)
      rwa [image_neg] at this
  · exact Iff.rfl

variable [TopologicalSpace M]

theorem curveOver_continuousOn_Icc (hcont : ∀ γ, Γ γ → ContinuousOn γ (Icc 0 1)) (h : CurveOver Γ I c) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    ContinuousOn c (Icc a b) := by
  rcases lt_or_ge a b with hab | hab
  · have h1 := hcont _ (h.2.2 a ha b hb hab)
    have h2 : ContinuousOn ((fun r => c (a + (b - a) * r)) ∘ fun u => (u - a) / (b - a)) (Icc a b) :=
      h1.comp (by fun_prop) fun u hu => ⟨div_nonneg (by linarith [hu.1]) (by linarith), (div_le_one (by linarith)).2 (by linarith [hu.2])⟩
    refine h2.congr fun u _ => ?_
    show c u = c (a + (b - a) * ((u - a) / (b - a)))
    rw [mul_div_cancel₀ _ (by linarith : b - a ≠ 0)]; congr 1; ring
  · intro x hx
    have : Icc a b ⊆ {x} := fun y hy => by rw [mem_singleton_iff]; linarith [hy.1, hy.2, hx.1, hx.2]
    exact (continuousWithinAt_singleton).mono this

end Classes

/-! ## 2. The curves of a union of two open parts, the second after the first -/

section Core

variable {X : Type*} [TopologicalSpace X] {Γ : (ℝ → X) → Prop} {P₁ P₂ : Set X} {I : Set ℝ} {c : ℝ → X}

/-- **A curve does not come back**: `X = P₁ ∪ P₂`, and no curve of `P₂` enters `P₁`. Then no curve of `X` enters `P₁`. -/
theorem mem_of_later (hcont : ∀ γ, Γ γ → ContinuousOn γ (Icc 0 1)) (o₁ : IsOpen P₁) (o₂ : IsOpen P₂) (hc12 : P₁ ∪ P₂ = univ)
    (hfut : ∀ γ, Γ γ → (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ P₂) → γ 1 ∈ P₁ → γ 0 ∈ P₁) (hc : CurveOver Γ I c) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (hst : s ≤ t) (h : c t ∈ P₁) : c s ∈ P₁ := by
  by_contra hn
  have hC := curveOver_continuousOn_Icc hcont hc hs ht
  have hK : IsCompact (Icc s t ∩ c ⁻¹' P₁ᶜ) := isCompact_Icc.of_isClosed_subset (hC.preimage_isClosed_of_isClosed isClosed_Icc o₁.isClosed_compl) inter_subset_left
  obtain ⟨z, ⟨hz, hzP⟩, hmax⟩ := hK.exists_isGreatest ⟨s, left_mem_Icc.2 hst, hn⟩
  have hzt : z < t := lt_of_le_of_ne hz.2 fun e => hzP (e ▸ h)
  have hz2 : c z ∈ P₂ := (hc12.ge (mem_univ (c z))).resolve_left hzP
  have h1 : ∀ᶠ u in 𝓝[Icc s t] z, c u ∈ P₂ := (hC z hz).eventually (o₂.mem_nhds hz2)
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set w := min t (z + δ / 2) with hw
  have hzw : z < w := lt_min hzt (by linarith)
  have hwt : w ≤ t := min_le_left _ _
  have hwδ : w ≤ z + δ / 2 := min_le_right _ _
  have hzI : z ∈ I := hc.2.1.out hs ht hz
  have hwI : w ∈ I := hc.2.1.out hs ht ⟨hz.1.trans hzw.le, hwt⟩
  have h3 := hfut _ (hc.2.2 z hzI w hwI hzw) (fun r hr => by
    have k1 : z ≤ z + (w - z) * r := by nlinarith [hr.1]
    have k2 : z + (w - z) * r ≤ w := by nlinarith [hr.2]
    refine h2 ⟨?_, hz.1.trans k1, k2.trans hwt⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith) ?_
  · exact hzP (by simpa using h3)
  · have : c w ∈ P₁ := by
      by_contra hn'
      exact absurd (hmax ⟨⟨hz.1.trans hzw.le, hwt⟩, hn'⟩) (not_le.2 hzw)
    simpa using this

/-- **The part in `P₁` of an inextendible curve of `X` is inextendible in `P₁`.** Two curves that agree at a point of `P₁ ∩ P₂` are joined there (`hcat`). -/
theorem inextendible_first [T2Space X] (hcont : ∀ γ, Γ γ → ContinuousOn γ (Icc 0 1)) (hcongr : ∀ γ γ', Γ γ → (∀ s ∈ Icc (0 : ℝ) 1, γ' s = γ s) → Γ γ')
    (hcat : ∀ (I : Set ℝ) (c : ℝ → X) (t₀ : ℝ), t₀ ∈ I → c t₀ ∈ P₁ ∩ P₂ → I.OrdConnected → CurveOver Γ (I ∩ Iic t₀) c → CurveOver Γ (I ∩ Ici t₀) c → CurveOver Γ I c)
    (o₁ : IsOpen P₁) (o₂ : IsOpen P₂) (hc12 : P₁ ∪ P₂ = univ) (hfut : ∀ γ, Γ γ → (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ P₂) → γ 1 ∈ P₁ → γ 0 ∈ P₁)
    (hc : IsInextendibleFor Γ I c) {I' : Set ℝ} {c' : ℝ → X} (h' : CurveOver Γ I' c') (hP : ∀ t ∈ I', c' t ∈ P₁) {φ : ℝ → ℝ}
    (hφ : StrictMonoOn φ {t ∈ I | c t ∈ P₁}) (hφI : MapsTo φ {t ∈ I | c t ∈ P₁} I') (hφo : (φ '' {t ∈ I | c t ∈ P₁}).OrdConnected)
    (hφc : ∀ t ∈ I, c t ∈ P₁ → c' (φ t) = c t) {t' : ℝ} (ht' : t' ∈ I') (hne : {t ∈ I | c t ∈ P₁}.Nonempty) : ∃ t ∈ I, c t ∈ P₁ ∧ c' t' = c t := by
  by_contra hnew
  push Not at hnew
  have hlater : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → c t ∈ P₁ → c s ∈ P₁ := fun s hs t ht => mem_of_later hcont o₁ o₂ hc12 hfut hc.1 hs ht
  by_cases hall : ∀ t ∈ I, c t ∈ P₁
  · have e : {t ∈ I | c t ∈ P₁} = I := by ext t; exact ⟨fun h => h.1, fun h => ⟨h, hall t h⟩⟩
    rw [e] at hφ hφI hφo
    exact hc.2 ⟨I', c', h', ⟨φ, hφ, hφI, hφo, fun t ht => hφc t ht (hall t ht)⟩, t', ht', fun t ht => hnew t ht (hall t ht)⟩
  push Not at hall
  obtain ⟨z₁, hz₁, hz₁P⟩ := hall
  obtain ⟨a, haI, haP⟩ := hne
  have haz : a ≤ z₁ := le_of_not_ge fun h => hz₁P (hlater _ hz₁ _ haI h haP)
  -- the first time out of `P₁`
  have hC := curveOver_continuousOn_Icc hcont hc.1 haI hz₁
  have hK : IsCompact (Icc a z₁ ∩ c ⁻¹' P₁ᶜ) := isCompact_Icc.of_isClosed_subset (hC.preimage_isClosed_of_isClosed isClosed_Icc o₁.isClosed_compl) inter_subset_left
  obtain ⟨z, ⟨hz, hzP⟩, hmin⟩ := hK.exists_isLeast ⟨z₁, right_mem_Icc.2 haz, hz₁P⟩
  have hzI : z ∈ I := hc.1.2.1.out haI hz₁ hz
  have hazlt : a < z := lt_of_le_of_ne hz.1 fun e => hzP (e ▸ haP)
  have hbelow : ∀ t ∈ I, t < z → c t ∈ P₁ := fun t ht htz => by
    rcases le_total a t with h | h
    · by_contra hn; exact absurd (hmin ⟨⟨h, htz.le.trans hz.2⟩, hn⟩) (not_le.2 htz)
    · exact hlater _ ht _ haI h haP
  have habove : ∀ t ∈ I, z ≤ t → c t ∉ P₁ := fun t ht h h1 => hzP (hlater _ hzI _ ht h h1)
  have hIcoI : ∀ t ∈ Ico a z, t ∈ I := fun t ht => hc.1.2.1.out haI hzI ⟨ht.1, ht.2.le⟩
  haveI : (𝓝[<] z).NeBot := inferInstance
  have hle : 𝓝[<] z ≤ 𝓝[Icc a z₁] z := le_inf nhdsWithin_le_nhds (le_principal_iff.2 (by
    filter_upwards [Ico_mem_nhdsLT hazlt] with u hu using ⟨hu.1, hu.2.le.trans hz.2⟩))
  have hlim : Tendsto c (𝓝[<] z) (𝓝 (c z)) := (hC z hz).mono_left hle
  have haa : a ∈ {t ∈ I | c t ∈ P₁} := ⟨haI, haP⟩
  have ht'φ : t' ∉ φ '' {t ∈ I | c t ∈ P₁} := by
    rintro ⟨t, ht, rfl⟩; exact hnew t ht.1 ht.2 (hφc t ht.1 ht.2)
  rcases lt_or_ge (φ a) t' with hat | hat
  · -- the new point is after the curve: the curve would have two limits
    have hub : ∀ t ∈ {t ∈ I | c t ∈ P₁}, φ t < t' := fun t ht => by
      by_contra hn
      exact ht'φ (hφo.out (mem_image_of_mem φ haa) (mem_image_of_mem φ ht) ⟨hat.le, not_lt.1 hn⟩)
    set w := sSup (φ '' {t ∈ I | c t ∈ P₁}) with hw
    have hbdd : BddAbove (φ '' {t ∈ I | c t ∈ P₁}) := ⟨t', by rintro _ ⟨t, ht, rfl⟩; exact (hub t ht).le⟩
    have haw : φ a ≤ w := le_csSup hbdd (mem_image_of_mem φ haa)
    have hwt : w ≤ t' := csSup_le ⟨_, mem_image_of_mem φ haa⟩ (by rintro _ ⟨t, ht, rfl⟩; exact (hub t ht).le)
    have hwI : w ∈ I' := h'.2.1.out (hφI haa) ht' ⟨haw, hwt⟩
    have hφlim : Tendsto φ (𝓝[<] z) (𝓝[Icc (φ a) t'] w) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => ?_⟩
        · obtain ⟨_, ⟨s, hs, rfl⟩, h2⟩ := exists_lt_of_lt_csSup ⟨_, mem_image_of_mem φ haa⟩ hy
          have hsz : s < z := lt_of_not_ge fun h => habove s hs.1 h hs.2
          filter_upwards [Ico_mem_nhdsLT (max_lt hsz hazlt)] with u hu
          have huI := hIcoI u ⟨(le_max_right _ _).trans hu.1, hu.2⟩
          exact h2.trans_le (hφ.monotoneOn hs ⟨huI, hbelow u huI hu.2⟩ ((le_max_left _ _).trans hu.1))
        · filter_upwards [Ico_mem_nhdsLT hazlt] with u hu
          exact (le_csSup hbdd (mem_image_of_mem φ ⟨hIcoI u hu, hbelow u (hIcoI u hu) hu.2⟩)).trans_lt hy
      · filter_upwards [Ico_mem_nhdsLT hazlt] with u hu
        have hu' : u ∈ {t ∈ I | c t ∈ P₁} := ⟨hIcoI u hu, hbelow u (hIcoI u hu) hu.2⟩
        exact ⟨hφ.monotoneOn haa hu' hu.1, (hub u hu').le⟩
    have h1 : Tendsto (fun u => c' (φ u)) (𝓝[<] z) (𝓝 (c' w)) := ((curveOver_continuousOn_Icc hcont h' (hφI haa) ht') w ⟨haw, hwt⟩).tendsto.comp hφlim
    have h2 : Tendsto c (𝓝[<] z) (𝓝 (c' w)) := h1.congr' (by
      filter_upwards [Ico_mem_nhdsLT hazlt] with u hu using hφc u (hIcoI u hu) (hbelow u (hIcoI u hu) hu.2))
    exact hzP (tendsto_nhds_unique hlim h2 ▸ hP w hwI)
  · -- the new point is before the curve: the curve is joined to it at a point of `P₁ ∩ P₂`
    have hlow : ∀ t ∈ {t ∈ I | c t ∈ P₁}, t' < φ t := fun t ht => by
      by_contra hn
      exact ht'φ (hφo.out (mem_image_of_mem φ ht) (mem_image_of_mem φ haa) ⟨not_lt.1 hn, hat⟩)
    have hz2 : c z ∈ P₂ := (hc12.ge (mem_univ (c z))).resolve_left hzP
    obtain ⟨t₀, ht₀P, ht₀⟩ := ((hlim.eventually (o₂.mem_nhds hz2)).and (Ico_mem_nhdsLT hazlt)).exists
    have ht₀I := hIcoI t₀ ht₀
    have ht₀1 : t₀ ∈ {t ∈ I | c t ∈ P₁} := ⟨ht₀I, hbelow t₀ ht₀I ht₀.2⟩
    set k := φ t₀ - t₀ with hk
    set d : ℝ → X := fun u => if u ≤ t₀ then c' (u + k) else c u with hd
    have hdt : d t₀ = c t₀ := by simp only [hd, le_refl, if_true, hk]; rw [add_sub_cancel]; exact hφc t₀ ht₀1.1 ht₀1.2
    have hd1 : ∀ u, u ≤ t₀ → d u = c' (u + k) := fun u hu => if_pos hu
    have hd2 : ∀ u, t₀ ≤ u → d u = c u := fun u hu => by
      rcases hu.eq_or_lt with e | e
      · rw [← e, hdt]
      · exact if_neg (not_le.2 e)
    have hcong : ∀ {J : Set ℝ} {g g' : ℝ → X}, CurveOver Γ J g → (∀ u ∈ J, g' u = g u) → CurveOver Γ J g' := fun {J g g'} hg he =>
      ⟨hg.1, hg.2.1, fun a ha b hb hab => hcongr _ _ (hg.2.2 a ha b hb hab) fun s hs => he _ (hg.2.1.out ha hb ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩)⟩
    set Il : Set ℝ := {u | u + k ∈ I'} ∩ Iic t₀ with hIl
    set Ir : Set ℝ := I ∩ Ici t₀ with hIr
    have ht₀l : t₀ ∈ Il := ⟨by show t₀ + k ∈ I'; rw [hk, add_sub_cancel]; exact hφI ht₀1, le_refl t₀⟩
    have ht₀r : t₀ ∈ Ir := ⟨ht₀I, le_refl t₀⟩
    have e1 : (Il ∪ Ir) ∩ Iic t₀ = Il := by
      ext u; constructor
      · rintro ⟨h | h, h2⟩
        · exact h
        · have e : u = t₀ := le_antisymm h2 h.2
          rw [e]; exact ht₀l
      · exact fun h => ⟨Or.inl h, h.2⟩
    have e2 : (Il ∪ Ir) ∩ Ici t₀ = Ir := by
      ext u; constructor
      · rintro ⟨h | h, h2⟩
        · have e : u = t₀ := le_antisymm h.2 h2
          rw [e]; exact ht₀r
        · exact h
      · exact fun h => ⟨Or.inr h, h.2⟩
    have hsh := curveOver_shift h' k
    have ol : Il.OrdConnected := hsh.2.1.inter ordConnected_Iic
    have or' : Ir.OrdConnected := hc.1.2.1.inter ordConnected_Ici
    have hoc : (Il ∪ Ir).OrdConnected := ⟨fun x hx y hy u hu => by
      rcases le_total u t₀ with h | h
      · refine Or.inl ?_
        have hx' : x ∈ Il := by rw [← e1]; exact ⟨hx, hu.1.trans h⟩
        exact ol.out hx' ht₀l ⟨hu.1, h⟩
      · refine Or.inr ?_
        have hy' : y ∈ Ir := by rw [← e2]; exact ⟨hy, h.trans hu.2⟩
        exact or'.out ht₀r hy' ⟨h, hu.2⟩⟩
    have hcurve : CurveOver Γ (Il ∪ Ir) d := by
      refine hcat _ _ t₀ (Or.inl ht₀l) (by rw [hdt]; exact ⟨ht₀1.2, ht₀P⟩) hoc ?_ ?_
      · rw [e1]; exact hcong (curveOver_mono hsh inter_subset_left ⟨t₀, ht₀l⟩ ol) fun u hu => hd1 u hu.2
      · rw [e2]; exact hcong (curveOver_mono hc.1 inter_subset_left ⟨t₀, ht₀r⟩ or') fun u hu => hd2 u hu.2
    have hI1 : ∀ t ∈ I, t ≤ t₀ → t ∈ {t ∈ I | c t ∈ P₁} := fun t ht h => ⟨ht, hbelow t ht (h.trans_lt ht₀.2)⟩
    refine hc.2 ⟨Il ∪ Ir, d, hcurve, ⟨fun t => if t ≤ t₀ then φ t - k else t, ?_, ?_, ⟨?_⟩, ?_⟩, t' - k, Or.inl ⟨by simpa using ht', ?_⟩, ?_⟩
    · intro s hs t ht hst
      show (if s ≤ t₀ then φ s - k else s) < if t ≤ t₀ then φ t - k else t
      split_ifs with h1 h2 h2
      · linarith [hφ (hI1 s hs h1) (hI1 t ht h2) hst]
      · have := hφ.monotoneOn (hI1 s hs h1) ht₀1 h1; rw [hk]; linarith
      · linarith
      · exact hst
    · intro t ht
      show (if t ≤ t₀ then φ t - k else t) ∈ _
      split_ifs with h1
      · refine Or.inl ⟨by simpa using hφI (hI1 t ht h1), ?_⟩
        have := hφ.monotoneOn (hI1 t ht h1) ht₀1 h1
        show φ t - k ≤ t₀; rw [hk]; linarith
      · exact Or.inr ⟨ht, (not_le.1 h1).le⟩
    · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ u hu
      simp only at hu
      rcases le_or_gt u t₀ with h | h
      · have hs1 : s ≤ t₀ := by
          by_contra hn; rw [if_neg hn] at hu; exact hn (hu.1.trans h)
        rw [if_pos hs1] at hu
        obtain ⟨v, hv, hv2⟩ := hφo.out (mem_image_of_mem φ (hI1 s hs hs1)) (mem_image_of_mem φ ht₀1) (⟨by linarith [hu.1], by rw [hk]; linarith⟩ : u + k ∈ Icc (φ s) (φ t₀))
        have hvt : v ≤ t₀ := by
          by_contra hn
          have := hφ ht₀1 hv (not_le.1 hn); rw [hv2, hk] at this; linarith
        exact ⟨v, hv.1, by show (if v ≤ t₀ then φ v - k else v) = u; rw [if_pos hvt, hv2]; ring⟩
      · have ht1 : ¬ t ≤ t₀ := fun hn => by
          rw [if_pos hn] at hu
          have := hφ.monotoneOn (hI1 t ht hn) ht₀1 hn; rw [hk] at hu; linarith [hu.2]
        rw [if_neg ht1] at hu
        exact ⟨u, hc.1.2.1.out ht₀I ht ⟨h.le, hu.2⟩, if_neg (not_le.2 h)⟩
    · intro t ht
      show d (if t ≤ t₀ then φ t - k else t) = c t
      split_ifs with h1
      · have := hφ.monotoneOn (hI1 t ht h1) ht₀1 h1
        rw [hd1 _ (by rw [hk]; linarith), sub_add_cancel]; exact hφc t ht (hI1 t ht h1).2
      · exact hd2 t (not_le.1 h1).le
    · have := hlow t₀ ht₀1; show t' - k ≤ t₀; rw [hk]; linarith
    · intro t ht h
      rw [hd1 _ (by have := hlow t₀ ht₀1; rw [hk]; linarith), sub_add_cancel] at h
      by_cases hP1 : c t ∈ P₁
      · exact hnew t ht hP1 h
      · exact hP1 (h ▸ hP t' ht')

end Core

/-! ## 3. The causal curves of record in the two directions of time -/

section Record

variable {κ : ℝ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {A : SingularKStructure κ M} {B : SingularKStructure κ N}

/-- **Transfer of the clause at an interaction** along a strictly increasing change of parameter which carries small windows into windows. -/
theorem vertexClause_transfer {R : KAmb 2 → KAmb 2 → Prop} {γ c : ℝ → M} {f : ℝ → ℝ} {s t : ℝ} (hst : c s = γ t)
    (hf : ∀ ε > 0, ∃ ε' > 0, ∀ u ∈ parWin s ε', f u ∈ parWin t ε ∧ c u = γ (f u)) (hmono : ∀ u v, u < v → f u < f v) (h : A.VertexClause R γ t) :
    A.VertexClause R c s := by
  obtain ⟨S, tS, B, φ, hφ, hO, ε, hε, hsrc, hw⟩ := h
  obtain ⟨ε', hε', hW⟩ := hf ε hε
  refine ⟨S, tS, B, φ, hφ, hst ▸ hO, ε', hε', fun s₁ h₁ => (hW s₁ h₁).2 ▸ hsrc _ (hW s₁ h₁).1, fun s₁ h₁ s₂ h₂ h12 hor q₁ q₂ hq₁ hq₂ => ?_⟩
  rw [(hW s₁ h₁).2, (hW s₂ h₂).2] at hor
  rw [(hW s₁ h₁).2] at hq₁
  rw [(hW s₂ h₂).2] at hq₂
  exact hw _ (hW s₁ h₁).1 _ (hW s₂ h₂).1 (hmono _ _ h12) hor q₁ q₂ hq₁ hq₂

theorem isCurveV_congr {R : KAmb 2 → KAmb 2 → Prop} {γ γ' : ℝ → M} (hγ : A.IsCurveV R γ) (h : ∀ s ∈ Icc (0 : ℝ) 1, γ' s = γ s) : A.IsCurveV R γ' :=
  ⟨isCurve_congr hγ.1 h, fun s hs hi => vertexClause_transfer (f := id) (h s hs) (fun ε hε => ⟨ε, hε, fun u hu => ⟨hu, h u hu.2⟩⟩) (fun _ _ h => h)
    (hγ.2 s hs (h s hs ▸ hi))⟩

omit [TopologicalSpace M] in
/-- The affine changes of parameter carry windows into windows. -/
theorem affine_window {γ : ℝ → M} {a b a' b' : ℝ} (hab : a < b) (hab' : a' < b') {s : ℝ} (hs' : a' < a + (b - a) * s ∨ a' ≤ a)
    (hs'' : a + (b - a) * s < b' ∨ b ≤ b') : ∀ ε > 0, ∃ ε' > 0, ∀ u ∈ parWin s ε', (a + (b - a) * u - a') / (b' - a') ∈ parWin ((a + (b - a) * s - a') / (b' - a')) ε ∧
      γ (a + (b - a) * u) = (fun r => γ (a' + (b' - a') * r)) ((a + (b - a) * u - a') / (b' - a')) := by
  intro ε hε
  have hk : 0 < b - a := sub_pos.2 hab
  have hk' : 0 < b' - a' := sub_pos.2 hab'
  obtain ⟨ε₁, hε₁, h1⟩ : ∃ ε₁ > 0, ∀ u ∈ parWin s ε₁, a' ≤ a + (b - a) * u := by
    rcases hs' with h | h
    · refine ⟨(a + (b - a) * s - a') / (b - a), div_pos (by linarith) hk, fun u hu => ?_⟩
      have := hu.1.1
      rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ hk] at this
      linarith
    · exact ⟨1, one_pos, fun u hu => by nlinarith [hu.2.1]⟩
  obtain ⟨ε₂, hε₂, h2⟩ : ∃ ε₂ > 0, ∀ u ∈ parWin s ε₂, a + (b - a) * u ≤ b' := by
    rcases hs'' with h | h
    · refine ⟨(b' - (a + (b - a) * s)) / (b - a), div_pos (by linarith) hk, fun u hu => ?_⟩
      have := hu.1.2
      rw [← sub_lt_iff_lt_add', lt_div_iff₀ hk] at this
      linarith
    · exact ⟨1, one_pos, fun u hu => by nlinarith [hu.2.2]⟩
  refine ⟨min (min ε₁ ε₂) (ε * (b' - a') / (b - a)), lt_min (lt_min hε₁ hε₂) (by positivity), fun u hu => ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩⟩
  · have h3 := hu.1.1
    have h4 : s - ε * (b' - a') / (b - a) < u := by linarith [min_le_right (min ε₁ ε₂) (ε * (b' - a') / (b - a))]
    rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ hk] at h4
    rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', ← sub_div, div_lt_iff₀ hk']; linarith
  · have h3 := hu.1.2
    have h4 : u < s + ε * (b' - a') / (b - a) := by linarith [min_le_right (min ε₁ ε₂) (ε * (b' - a') / (b - a))]
    rw [← sub_lt_iff_lt_add', lt_div_iff₀ hk] at h4
    rw [← sub_lt_iff_lt_add', ← sub_div, div_lt_iff₀ hk']; linarith
  · exact div_nonneg (by linarith [h1 u (InextensibleCurves.parWin_mono ((min_le_left _ _).trans (min_le_left _ _)) hu)]) hk'.le
  · rw [div_le_one hk']; linarith [h2 u (InextensibleCurves.parWin_mono ((min_le_left _ _).trans (min_le_right _ _)) hu)]
  · show _ = γ (a' + (b' - a') * _)
    rw [mul_div_cancel₀ _ hk'.ne']; congr 1; ring

theorem isCurveV_comp_affine {R : KAmb 2 → KAmb 2 → Prop} {γ : ℝ → M} (hγ : A.IsCurveV R γ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    A.IsCurveV R fun r => γ (a + (b - a) * r) := by
  refine ⟨hγ.1.comp_affine ha hab hb, fun s hs hi => ?_⟩
  have hs1 : a + (b - a) * s ∈ Icc (0 : ℝ) 1 := affine_mem_Icc ha hab hb hs
  refine vertexClause_transfer (γ := γ) (t := a + (b - a) * s) rfl (f := fun u => a + (b - a) * u) (fun ε hε => ?_) (fun u v huv => by nlinarith) (hγ.2 _ hs1 hi)
  obtain ⟨ε', h1, h2⟩ := affine_window (γ := γ) hab one_pos (s := s) (Or.inr ha) (Or.inr hb) ε hε
  refine ⟨ε', h1, fun u hu => ⟨?_, rfl⟩⟩
  have := (h2 u hu).1
  simpa using this

/-- **An isomorphism carries the causal curves of record**, the clause at the interactions included. -/
theorem isCurveV_of_isIso {ψ : OpenPartialHomeomorph M N} (hψ : A.IsIso B ψ) {γ : ℝ → M} (hγ : A.IsCurveV (KLe κ) γ)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ ψ.source) : B.IsCurveV (KLe κ) (ψ ∘ γ) := by
  refine ⟨hψ.isCurve (isKInvariant_kle κ) hγ.1 h, fun s hs hi => ?_⟩
  have hi' : A.IsInteraction (γ s) := by
    have := GX.CollisionGlue.isInteraction_of_isIso hψ.symm (ψ.map_source (h s hs)) hi
    rwa [ψ.left_inv (h s hs)] at this
  obtain ⟨S, tS, B', φ, hφ, hO, ε, hε, hsrc, hw⟩ := hγ.2 s hs hi'
  have e : ∀ u ∈ Icc (0 : ℝ) 1, (ψ.symm.trans φ) ((ψ ∘ γ) u) = φ (γ u) := fun u hu => by
    show φ (ψ.symm (ψ (γ u))) = _; rw [ψ.left_inv (h u hu)]
  refine ⟨S, tS, B', ψ.symm.trans φ, hψ.symm.trans hφ, by rw [e s hs]; exact hO, ε, hε, fun u hu => ?_, fun s₁ h₁ s₂ h₂ h12 => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨ψ.map_source (h u hu.2), by show ψ.symm (ψ (γ u)) ∈ φ.source; rw [ψ.left_inv (h u hu.2)]; exact hsrc u hu⟩
  · rw [e _ h₁.2, e _ h₂.2]; exact hw s₁ h₁ s₂ h₂ h12

theorem dir_congr (b : Bool) {γ γ' : ℝ → M} (hγ : dir b (A.IsCurveV (KLe κ)) γ) (h : ∀ s ∈ Icc (0 : ℝ) 1, γ' s = γ s) : dir b (A.IsCurveV (KLe κ)) γ' := by
  cases b
  · exact isCurveV_congr hγ fun s hs => h _ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · exact isCurveV_congr hγ h

theorem dir_continuousOn (b : Bool) {γ : ℝ → M} (hγ : dir b (A.IsCurveV (KLe κ)) γ) : ContinuousOn γ (Icc 0 1) := by
  cases b
  · have h1 : ContinuousOn ((fun t => γ (1 - t)) ∘ fun t => 1 - t) (Icc 0 1) := hγ.1.1.comp (by fun_prop) fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
    exact h1.congr fun u _ => by show γ u = γ (1 - (1 - u)); rw [sub_sub_cancel]
  · exact hγ.1.1

/-- A curve on `[0, 1]` is one over the interval `[0, 1]`. -/
theorem curveOver_dir (b : Bool) {γ : ℝ → M} (hγ : dir b (A.IsCurveV (KLe κ)) γ) : CurveOver (dir b (A.IsCurveV (KLe κ))) (Icc 0 1) γ := by
  refine ⟨⟨0, le_rfl, zero_le_one⟩, ordConnected_Icc, fun x hx y hy hxy => ?_⟩
  cases b
  · have h1 := isCurveV_comp_affine hγ (a := 1 - y) (b := 1 - x) (by linarith [hy.2]) (by linarith) (by linarith [hx.1])
    have e : (fun t => (fun r => γ (x + (y - x) * r)) (1 - t)) = fun r => γ (1 - (1 - y + (1 - x - (1 - y)) * r)) := by
      funext r; show γ _ = γ _; congr 1; ring
    show A.IsCurveV _ _
    rw [e]; exact h1
  · exact isCurveV_comp_affine hγ hx.1 hxy hy.2

theorem dir_of_curveOver (b : Bool) {γ : ℝ → M} {I : Set ℝ} (hγ : CurveOver (dir b (A.IsCurveV (KLe κ))) I γ) (h0 : (0 : ℝ) ∈ I) (h1 : (1 : ℝ) ∈ I) :
    dir b (A.IsCurveV (KLe κ)) γ := by
  have := hγ.2.2 0 h0 1 h1 one_pos
  simpa using this

/-- An isometric embedding carries the curves of record, in the two directions of time. -/
theorem dir_comp (b : Bool) {i : M → N} (hi : A.IsIsometricEmbedding B i) {γ : ℝ → M} (hγ : dir b (A.IsCurveV (KLe κ)) γ) :
    dir b (B.IsCurveV (KLe κ)) (i ∘ γ) := by
  obtain ⟨ψ, hs, rfl, hψ⟩ := hi
  have hS : ∀ x, x ∈ ψ.source := fun x => hs ▸ mem_univ x
  cases b
  · exact isCurveV_of_isIso hψ (γ := fun t => γ (1 - t)) hγ fun _ _ => hS _
  · exact isCurveV_of_isIso hψ (γ := γ) hγ fun _ _ => hS _

/-- An isometric embedding has an inverse on its image, which carries the curves of record of the image. -/
theorem exists_inverse {i : M → N} (hi : A.IsIsometricEmbedding B i) : ∃ g : N → M, (∀ x, g (i x) = x) ∧
    ∀ (b : Bool) (γ : ℝ → N), dir b (B.IsCurveV (KLe κ)) γ → (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ range i) → dir b (A.IsCurveV (KLe κ)) (g ∘ γ) := by
  obtain ⟨ψ, hs, rfl, hψ⟩ := hi
  have ht : ∀ y ∈ range (ψ : M → N), y ∈ ψ.target := by rintro _ ⟨x, rfl⟩; exact ψ.map_source (hs ▸ mem_univ x)
  refine ⟨ψ.symm, fun x => ψ.left_inv (hs ▸ mem_univ x), fun b γ hγ h => ?_⟩
  cases b
  · exact isCurveV_of_isIso hψ.symm (γ := fun t => γ (1 - t)) hγ fun s hs => ht _ (h _ ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  · exact isCurveV_of_isIso hψ.symm (γ := γ) hγ fun s hs => ht _ (h s hs)

theorem curveOver_comp (b : Bool) {i : M → N} (hi : A.IsIsometricEmbedding B i) {I : Set ℝ} {c : ℝ → M} (hc : CurveOver (dir b (A.IsCurveV (KLe κ))) I c) :
    CurveOver (dir b (B.IsCurveV (KLe κ))) I (i ∘ c) :=
  ⟨hc.1, hc.2.1, fun a ha b' hb hab => dir_comp b hi (hc.2.2 a ha b' hb hab)⟩

/-- **Two causal curves are joined at a point which is not an interaction.** -/
theorem curveOver_concat (hκ : κ ≤ 0) (b : Bool) {I : Set ℝ} {c : ℝ → M} {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hn : ¬ A.IsInteraction (c t₀)) (ho : I.OrdConnected)
    (h₁ : CurveOver (dir b (A.IsCurveV (KLe κ))) (I ∩ Iic t₀) c) (h₂ : CurveOver (dir b (A.IsCurveV (KLe κ))) (I ∩ Ici t₀) c) :
    CurveOver (dir b (A.IsCurveV (KLe κ))) I c := by
  have key : ∀ {I : Set ℝ} {c : ℝ → M} {t₀ : ℝ}, t₀ ∈ I → ¬ A.IsInteraction (c t₀) → I.OrdConnected → CurveOver (A.IsCurveV (KLe κ)) (I ∩ Iic t₀) c →
      CurveOver (A.IsCurveV (KLe κ)) (I ∩ Ici t₀) c → CurveOver (A.IsCurveV (KLe κ)) I c := by
    intro I c t₀ ht₀ hn ho h₁ h₂
    refine ⟨⟨t₀, ht₀⟩, ho, fun x hx y hy hxy => ?_⟩
    rcases le_or_gt y t₀ with h | hy0
    · exact h₁.2.2 x ⟨hx, hxy.le.trans h⟩ y ⟨hy, h⟩ hxy
    rcases le_or_gt t₀ x with h | hx0
    · exact h₂.2.2 x ⟨hx, h⟩ y ⟨hy, h.trans hxy.le⟩ hxy
    have t1 : t₀ ∈ I ∩ Iic t₀ := ⟨ht₀, le_refl t₀⟩
    have t2 : t₀ ∈ I ∩ Ici t₀ := ⟨ht₀, le_refl t₀⟩
    have g1 := h₁.2.2 x ⟨hx, hx0.le⟩ t₀ t1 hx0
    have g2 := h₂.2.2 t₀ t2 y ⟨hy, hy0.le⟩ hy0
    refine ⟨?_, fun s hs hi => ?_⟩
    · have k1 := (causalCurveIn_iff (A := A) hκ).2 ⟨h₁.1, h₁.2.1, fun a ha b hb hab => (h₁.2.2 a ha b hb hab).1⟩
      have k2 := (causalCurveIn_iff (A := A) hκ).2 ⟨h₂.1, h₂.2.1, fun a ha b hb hab => (h₂.2.2 a ha b hb hab).1⟩
      have k3 := Causal.CurveOn.concat (leCausality A).isRelFamily_le (k1.curve x ⟨hx, hx0.le⟩ t₀ t1) (k2.curve t₀ t2 y ⟨hy, hy0.le⟩) hx0.le hy0.le rfl
      have k4 : (leCausality A).CausalCurveOn ⊤ c x y := k3.congr fun t _ => by simp
      exact ((causalCurveIn_iff hκ).1 (k4.causalCurveIn_Icc hxy.le)).2.2 x (left_mem_Icc.2 hxy.le) y (right_mem_Icc.2 hxy.le) hxy
    · have hne : x + (y - x) * s ≠ t₀ := fun e => hn (e ▸ hi)
      rcases lt_or_gt_of_ne hne with h | h
      · have hsx : x ≤ x + (y - x) * s := by nlinarith [hs.1]
        have hw := affine_window (γ := c) hxy hx0 (s := s) (Or.inr le_rfl) (Or.inl h)
        have e : c (x + (y - x) * s) = (fun r => c (x + (t₀ - x) * r)) ((x + (y - x) * s - x) / (t₀ - x)) := by
          show _ = c (x + (t₀ - x) * _); rw [mul_div_cancel₀ _ (by linarith : t₀ - x ≠ 0)]; congr 1; ring
        refine vertexClause_transfer (γ := fun r => c (x + (t₀ - x) * r)) (t := (x + (y - x) * s - x) / (t₀ - x)) e (f := fun u => (x + (y - x) * u - x) / (t₀ - x)) hw (fun u v huv => div_lt_div_of_pos_right (by nlinarith) (by linarith)) (g1.2 _ ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩ ?_)
        rw [← e]; exact hi
      · have hsy : x + (y - x) * s ≤ y := by nlinarith [hs.2]
        have hw := affine_window (γ := c) hxy hy0 (s := s) (Or.inl h) (Or.inr le_rfl)
        have e : c (x + (y - x) * s) = (fun r => c (t₀ + (y - t₀) * r)) ((x + (y - x) * s - t₀) / (y - t₀)) := by
          show _ = c (t₀ + (y - t₀) * _); rw [mul_div_cancel₀ _ (by linarith : y - t₀ ≠ 0)]; congr 1; ring
        refine vertexClause_transfer (γ := fun r => c (t₀ + (y - t₀) * r)) (t := (x + (y - x) * s - t₀) / (y - t₀)) e (f := fun u => (x + (y - x) * u - t₀) / (y - t₀)) hw (fun u v huv => div_lt_div_of_pos_right (by nlinarith) (by linarith)) (g2.2 _ ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩ ?_)
        rw [← e]; exact hi
  cases b
  · have k1 := curveOver_neg h₁
    have k2 := curveOver_neg h₂
    simp only [dir, cond_false, rev_rev] at k1 k2
    have e1 : -(I ∩ Iic t₀) = -I ∩ Ici (-t₀) := by ext u; simp
    have e2 : -(I ∩ Ici t₀) = -I ∩ Iic (-t₀) := by ext u; simp
    rw [e1] at k1; rw [e2] at k2
    have k3 := curveOver_neg (key (I := -I) (c := fun t => c (-t)) (t₀ := -t₀) (by simpa using ht₀) (by simpa using hn)
      ⟨fun x hx y hy z hz => ho.out hy hx ⟨by linarith [hz.2], by linarith [hz.1]⟩⟩ k2 k1)
    have k4 : CurveOver (rev (A.IsCurveV (KLe κ))) I c := by simpa using k3
    exact k4
  · exact key ht₀ hn ho h₁ h₂

/-- **With no interaction, the curves of record over an interval are those of the Causality**, in the two directions of time. -/
theorem curveOver_iff (hκ : κ ≤ 0) (b : Bool) (hA : ∀ x, ¬ A.IsInteraction x) {C : Causal.Causality M} (hC : C.toPrecausality = A.precausality)
    {I : Set ℝ} {c : ℝ → M} : CurveOver (dir b (A.IsCurveV (KLe κ))) I c ↔ (dirC b C).CausalCurveIn ⊤ I c := by
  have key : ∀ {I : Set ℝ} {c : ℝ → M}, CurveOver (A.IsCurveV (KLe κ)) I c ↔ C.CausalCurveIn ⊤ I c := fun {I c} => by
    rw [InextensibleCurves.causalCurveIn_iff hκ hC]
    have e : A.IsCurveV (KLe κ) = A.IsCurve (KLe κ) := funext fun γ => propext (isCurveV_iff_of_not_interaction fun _ _ => hA _)
    rw [e]; exact Iff.rfl
  cases b
  · constructor
    · intro h
      have h1 := curveOver_neg h
      simp only [dir, cond_false, rev_rev] at h1
      have h2 := (key.1 h1).reverse
      have h3 : C.dual.CausalCurveIn ⊤ I c := by simpa using h2
      exact h3
    · intro h
      have h1 : C.CausalCurveIn ⊤ (-I) fun t => c (-t) := Causal.Causality.CausalCurveIn.reverse (C := C.dual) h
      have h2 := curveOver_neg (key.2 h1)
      have h3 : CurveOver (rev (A.IsCurveV (KLe κ))) I c := by simpa using h2
      exact h3
  · exact key

end Record

/-! ## 4. A spacetime with interactions and a spacetime of particles, with a common part after (before) `S` -/

section Order

variable {N : Type*} [TopologicalSpace N] {E : Causal.Causality N} {T P F : Set N} {I : Set ℝ} {c : ℝ → N}

/-- **A causal curve after a Cauchy surface goes on in the past, and stays after it or reaches it.** -/
theorem exists_extension_after (hu : P ∪ T ∪ F = univ) (hs : GX.SlicePushOff.IsSided E T P F) (hS : E.IsCauchySurface T)
    (hc : E.CausalCurveIn ⊤ I c) (hF : ∀ t ∈ I, c t ∈ F) : ∃ I' c', E.StrictlyExtends ⊤ I c I' c' ∧ ∀ t ∈ I', c' t ∈ T ∪ F := by
  have hext : E.Extensible ⊤ I c := by
    by_contra hn
    obtain ⟨x, ⟨⟨t, ht, rfl⟩, hx⟩, -⟩ := hS I c ⟨hc, hn⟩
    exact disjoint_left.1 hs.disjoint_future hx (hF t ht)
  obtain ⟨I', c', h1, ⟨φ, p1, p2, p3, p4⟩, t', ht', h3⟩ := hext
  have hfut : ∀ s ∈ I', ∀ t ∈ I', s ≤ t → c' s ∈ T ∪ F → c' t ∈ T ∪ F := fun s hs' t ht hst h => by
    rcases hs.future _ _ (h1.le_of_le hs' ht hst) h with e | e
    · rw [e]; exact h
    · exact Or.inr e
  obtain ⟨t₀, ht₀⟩ := hc.nonempty
  have hφF : ∀ t ∈ I, c' (φ t) ∈ F := fun t ht => (p4 t ht).symm ▸ hF t ht
  -- a new point which is not before `T`
  obtain ⟨t₁, ht₁, h4, h5⟩ : ∃ t₁ ∈ I', c' t₁ ∈ T ∪ F ∧ ∀ t ∈ I, c' t₁ ≠ c t := by
    by_cases h : c' t' ∈ T ∪ F
    · exact ⟨t', ht', h, h3⟩
    have hP : c' t' ∈ P := by
      rcases hu.ge (mem_univ (c' t')) with (h6 | h6) | h6
      · exact h6
      · exact absurd (Or.inl h6) h
      · exact absurd (Or.inr h6) h
    have hlt : t' ≤ φ t₀ := le_of_not_ge fun h6 => h (hfut _ (p2 ht₀) _ ht' h6 (Or.inr (hφF t₀ ht₀)))
    have hcont : ContinuousOn c' (Icc t' (φ t₀)) := Causal.CurveOn.continuousOn E.isRelFamily_le (h1.curve _ ht' _ (p2 ht₀))
    obtain ⟨u, hu1, hu2⟩ : ∃ u ∈ Icc t' (φ t₀), c' u ∈ T := by
      by_contra hn
      push Not at hn
      obtain ⟨u, hu1, hu2, hu3⟩ := (isPreconnected_Icc.image c' hcont) P F hs.isOpen_past hs.isOpen_future (by
        rintro _ ⟨u, hu1, rfl⟩
        rcases hu.ge (mem_univ (c' u)) with (h6 | h6) | h6
        · exact Or.inl h6
        · exact absurd h6 (hn u hu1)
        · exact Or.inr h6) ⟨_, mem_image_of_mem c' (left_mem_Icc.2 hlt), hP⟩ ⟨_, mem_image_of_mem c' (right_mem_Icc.2 hlt), hφF t₀ ht₀⟩
      exact disjoint_left.1 hs.disjoint hu2 hu3
    exact ⟨u, h1.ordConnected.out ht' (p2 ht₀) hu1, Or.inl hu2, fun t ht e => disjoint_left.1 hs.disjoint_future hu2 (e ▸ hF t ht)⟩
  set K : Set ℝ := {t ∈ I' | c' t ∈ T ∪ F} with hK
  have hKo : K.OrdConnected := ⟨fun x hx y hy z hz => ⟨h1.ordConnected.out hx.1 hy.1 hz, hfut x hx.1 z (h1.ordConnected.out hx.1 hy.1 hz) hz.1 hx.2⟩⟩
  exact ⟨K, c', ⟨⟨⟨t₁, ht₁, h4⟩, hKo, fun a ha b hb => h1.curve a ha.1 b hb.1⟩, ⟨φ, p1, fun t ht => ⟨p2 ht, Or.inr (hφF t ht)⟩, p3, p4⟩, t₁, ⟨ht₁, h4⟩, h5⟩,
    fun t ht => ht.2⟩

end Order

section Data

universe u v w

variable {M : Type u} {N : Type v} {W : Type w} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace W]

/-- What the causal curves of record reach from `S`, towards the future (`true`) or towards the past (`false`). -/
def reached (b : Bool) (A : SingularKStructure (-1) M) (S : Set M) : Set M := {y | ∃ γ, dir b (A.IsCurveV (KLe (-1))) γ ∧ γ 0 ∈ S ∧ γ 1 = y}

/-- **The data of the extension after (`b = true`) or before (`b = false`) the Cauchy surface `S`** (l.2775–2777).
`M` may have interactions and `S` is a Cauchy surface of it; `U` is an open part of `M` that contains `S` and that no causal curve towards the
future (the past) leaves; `f` is a Cauchy embedding of `U`, marked by `S`, in a spacetime `N` with particles and no interaction. The
set of the points that a causal curve reaches from `S` towards the future (the past) is closed. -/
structure IsExtensionData (b : Bool) (A : SingularKStructure (-1) M) (S : Set M) (Q : SingularKStructure (-1) W) (j : W → M) (C : Causal.Causality W)
    (B : SingularKStructure (-1) N) (D : Causal.Causality N) (f : W → N) : Prop where
  cauchy : IsCauchySurfaceV A S
  nonempty : S.Nonempty
  part : Q.IsIsometricEmbedding A j
  subset : S ⊆ range j
  stay : ∀ γ, dir b (A.IsCurveV (KLe (-1))) γ → γ 0 ∈ range j → ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ range j
  closed : IsClosed (reached b A S)
  particles : B.IsParticleStructure
  embedding : Q.IsCauchyEmbeddingFor B C D f (j ⁻¹' S)

namespace IsExtensionData

variable {b : Bool} {A : SingularKStructure (-1) M} {S : Set M} {Q : SingularKStructure (-1) W} {j : W → M} {C : Causal.Causality W} {B : SingularKStructure (-1) N}
  {D : Causal.Causality N} {f : W → N}

theorem nonemptyU (h : IsExtensionData b A S Q j C B D f) : Nonempty W := let ⟨_, hs⟩ := h.nonempty; let ⟨w, _⟩ := h.subset hs; ⟨w⟩

/-- `f(S)`. -/
def surf (S : Set M) (j : W → M) (f : W → N) : Set N := f '' (j ⁻¹' S)

theorem localInputs (h : IsExtensionData b A S Q j C B D f) : GX.CauchyReach.LocalInputs (dirC b D) := by
  have G := h.particles.localInputs h.embedding.2.2.1
  cases b
  · exact G.dual
  · exact G

theorem rough (h : IsExtensionData b A S Q j C B D f) : GX.CauchyReach.IsRoughCauchy (dirC b D) (surf S j f) := by
  have G : GX.CauchyReach.IsRoughCauchy D (surf S j f) := ⟨h.embedding.2.2.2.2.2.2.1, h.embedding.2.2.2.2.2.2.2⟩
  cases b
  · exact G.dual
  · exact G

variable [T2Space N] [SecondCountableTopology N]

theorem sides (h : IsExtensionData b A S Q j C B D f) :
    (dirC b D).Iminus ⊤ (surf S j f) ∪ surf S j f ∪ (dirC b D).Iplus ⊤ (surf S j f) = univ ∧
      GX.SlicePushOff.IsSided (dirC b D) (surf S j f) ((dirC b D).Iminus ⊤ (surf S j f)) ((dirC b D).Iplus ⊤ (surf S j f)) :=
  GX.CauchyReach.sides h.localInputs h.rough

omit [T2Space N] [SecondCountableTopology N] in
theorem curveOver_iff (h : IsExtensionData b A S Q j C B D f) {I : Set ℝ} {c : ℝ → N} :
    CurveOver (dir b (B.IsCurveV (KLe (-1)))) I c ↔ (dirC b D).CausalCurveIn ⊤ I c :=
  InteractionExtension.curveOver_iff (by norm_num) b h.particles.not_isInteraction h.embedding.2.2.1

omit [T2Space N] [SecondCountableTopology N] in
theorem exists_curve (h : IsExtensionData b A S Q j C B D f) {x y : N} (hxy : (dirC b D).le ⊤ x y) :
    ∃ γ, dir b (B.IsCurveV (KLe (-1))) γ ∧ γ 0 = x ∧ γ 1 = y := by
  have h1 := (Causal.Causality.causallyArcConnectedOn_iff.1 h.localInputs.arc ⊤ le_rfl x y).1 hxy
  obtain ⟨c, hc, h0, h1⟩ := h1
  exact ⟨c, dir_of_curveOver b (h.curveOver_iff.2 (hc.causalCurveIn_Icc zero_le_one)) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩, h0, h1⟩

omit [T2Space N] [SecondCountableTopology N] in
theorem le_of_curve (h : IsExtensionData b A S Q j C B D f) {γ : ℝ → N} (hγ : dir b (B.IsCurveV (KLe (-1))) γ) : (dirC b D).le ⊤ (γ 0) (γ 1) :=
  (h.curveOver_iff.1 (curveOver_dir b hγ)).le_of_le ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one

/-- The image of `U` is causally convex. -/
theorem mem_range_of_between (h : IsExtensionData b A S Q j C B D f) {x y z : N} (hxy : (dirC b D).le ⊤ x y) (hyz : (dirC b D).le ⊤ y z)
    (hx : x ∈ range f) (hz : z ∈ range f) : y ∈ range f := by
  have hD : D.IsCausal := (h.particles.globallyHyperbolic_of_isCauchySurface h.embedding.2.2.1 h.embedding.2.2.2.2.2.2.1 h.embedding.2.2.2.2.2.2.2).1.1
  have hcv := h.embedding.causallyConvexIn_range hD
  cases b
  · exact hcv.2 _ hz _ hx ⟨⟨x, rfl, hxy⟩, ⟨z, rfl, hyz⟩⟩
  · exact hcv.2 _ hx _ hz ⟨⟨z, rfl, hyz⟩, ⟨x, rfl, hxy⟩⟩

/-- **`N⁺ = f(U) ∪ I⁺(f(S))`** (with `I⁻` if `b = false`), an open part of `N`. -/
def ahead (h : IsExtensionData b A S Q j C B D f) : Opens N :=
  ⟨range f ∪ (dirC b D).Iplus ⊤ (surf S j f), h.embedding.1.isOpenEmbedding.isOpen_range.union h.sides.2.isOpen_future⟩

theorem mem_ahead (h : IsExtensionData b A S Q j C B D f) (w : W) : f w ∈ h.ahead := Or.inl ⟨w, rfl⟩

/-- `U` in `N⁺`. -/
def toAhead (h : IsExtensionData b A S Q j C B D f) (w : W) : h.ahead := ⟨f w, h.mem_ahead w⟩

theorem mem_range_of_le (h : IsExtensionData b A S Q j C B D f) {x z : N} (hx : x ∈ h.ahead) (hxz : (dirC b D).le ⊤ x z) (hz : z ∈ range f) : x ∈ range f := by
  rcases hx with hx | ⟨_, ⟨s, hs, rfl⟩, h1⟩
  · exact hx
  · exact h.mem_range_of_between ((dirC b D).le_of_lt h1) hxz ⟨s, rfl⟩ hz

theorem surf_union_subset (h : IsExtensionData b A S Q j C B D f) {x : N} (hx : x ∈ surf S j f ∪ (dirC b D).Iplus ⊤ (surf S j f)) : x ∈ h.ahead := by
  rcases hx with ⟨s, -, rfl⟩ | hx
  · exact h.mem_ahead s
  · exact Or.inr hx

theorem isIsometricEmbedding_toAhead (h : IsExtensionData b A S Q j C B D f) : Q.IsIsometricEmbedding (B.restrictOpens h.ahead) h.toAhead := by
  exact h.embedding.1.codRestrict h.ahead h.mem_ahead

/-- **The extended spacetime** `X = M ∪_U N⁺`. -/
abbrev Space (h : IsExtensionData b A S Q j C B D f) : Type (max u v) := Causal.Gluing j h.toAhead

/-- Its singular AdS structure. -/
def str (h : IsExtensionData b A S Q j C B D f) : SingularKStructure (-1) h.Space :=
  SingularChartStructure.glue h.part h.isIsometricEmbedding_toAhead

variable (h : IsExtensionData b A S Q j C B D f)

/-- `M` in `X`. -/
def fromM : M → h.Space := Causal.Gluing.ι₁ _ _

/-- `N⁺` in `X`. -/
def fromN : h.ahead → h.Space := Causal.Gluing.ι₂ _ _

theorem emb₁ : A.IsIsometricEmbedding h.str h.fromM := by
  haveI : Nonempty M := let ⟨s, _⟩ := h.nonempty; ⟨s⟩
  exact isIsoEmbedding_glue_ι₁ _ _

theorem emb₂ : (B.restrictOpens h.ahead).IsIsometricEmbedding h.str h.fromN := by
  haveI := h.nonemptyU
  haveI : Nonempty h.ahead := ⟨h.toAhead (Classical.arbitrary W)⟩
  exact isIsoEmbedding_glue_ι₂ _ _

theorem agree (w : W) : h.fromM (j w) = h.fromN (h.toAhead w) := Causal.Gluing.ι₁_j₁ w

theorem cover : range h.fromM ∪ range h.fromN = univ := Causal.Gluing.range_ι₁_union_range_ι₂

theorem eq_iff {x : M} {y : h.ahead} : h.fromM x = h.fromN y ↔ ∃ w : W, j w = x ∧ h.toAhead w = y :=
  Causal.Gluing.ι₁_eq_ι₂_iff h.part.injective h.isIsometricEmbedding_toAhead.injective

include h in
/-- A point of `U` whose image is after `f(S)` is after `S`. -/
theorem reached_of_after {w : W} (hw : f w ∈ (dirC b D).Iplus ⊤ (surf S j f)) : j w ∈ reached b A S := by
  obtain ⟨_, ⟨s, hs, rfl⟩, h1⟩ := hw
  obtain ⟨γ, hγ, h0, h2⟩ := h.exists_curve ((dirC b D).le_of_lt h1)
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hc := h.curveOver_iff.1 (curveOver_dir b hγ)
  have hr : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ range f := fun t ht =>
    h.mem_range_of_between (hc.le_of_le i0 ht ht.1) (hc.le_of_le ht i1 ht.2) (h0 ▸ mem_range_self s) (h2 ▸ mem_range_self w)
  obtain ⟨g, hg, hg'⟩ := exists_inverse h.embedding.1
  refine ⟨_, dir_comp b h.part (hg' b γ hγ hr), ?_, ?_⟩
  · show j (g (γ 0)) ∈ S; rw [h0, hg]; exact hs
  · show j (g (γ 1)) = j w; rw [h2, hg]

omit [T2Space N] [SecondCountableTopology N] in
include h in
/-- What is reached from `S` is in the common part. -/
theorem mem_of_reached {x : M} (hx : x ∈ reached b A S) : x ∈ range j := by
  obtain ⟨γ, hγ, h0, rfl⟩ := hx
  exact h.stay γ hγ (h.subset h0) 1 ⟨zero_le_one, le_rfl⟩

/-- **`X` is Hausdorff**: if `uₙ → x ∈ M ∖ U` and `f(uₙ) → y ∈ N⁺ ∖ f(U)`, then `uₙ` is after `S`, so `x` is. -/
theorem t2Space [T2Space M] : T2Space h.Space := by
  refine (t2Space_gluing_iff h.part.isOpenEmbedding h.isIsometricEmbedding_toAhead.isOpenEmbedding).2 ⟨inferInstance, inferInstance, ?_⟩
  rintro x y ⟨hx, hy, hn⟩
  rw [h.part.isOpenEmbedding.isOpen_range.frontier_eq] at hx
  rw [h.isIsometricEmbedding_toAhead.isOpenEmbedding.isOpen_range.frontier_eq] at hy
  have hxJ : x ∉ reached b A S := fun hJ => hx.2 (h.mem_of_reached hJ)
  have hyF : (y : N) ∈ (dirC b D).Iplus ⊤ (surf S j f) := y.2.resolve_left fun ⟨w, hw⟩ => hy.2 ⟨w, Subtype.ext hw⟩
  obtain ⟨w, h1, h2⟩ := hn _ (h.closed.isOpen_compl.mem_nhds hxJ) _ (continuous_subtype_val.continuousAt.preimage_mem_nhds (h.sides.2.isOpen_future.mem_nhds hyF))
  exact h1 (h.reached_of_after h2)

/-- **The interactions of `X` are those of `M`.** -/
theorem isInteraction_iff (z : h.Space) : h.str.IsInteraction z ↔ ∃ x, A.IsInteraction x ∧ h.fromM x = z := by
  constructor
  · intro hz
    rcases h.cover.ge (mem_univ z) with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨x, (isInteraction_iff_of_embedding h.emb₁ x).2 hz, rfl⟩
    · exact absurd ((isInteraction_iff_of_embedding h.emb₂ y).2 hz) (h.particles.restrictOpens.not_isInteraction y)
  · rintro ⟨x, hx, rfl⟩; exact (isInteraction_iff_of_embedding h.emb₁ x).1 hx

/-- No causal curve of `N⁺` enters `f(U)`. -/
theorem first_of_later (γ : ℝ → h.Space) (hγ : dir b (h.str.IsCurveV (KLe (-1))) γ) (h2 : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ range h.fromN)
    (h1 : γ 1 ∈ range h.fromM) : γ 0 ∈ range h.fromM := by
  obtain ⟨g, hg, hg'⟩ := exists_inverse h.emb₂
  have hδ := h.le_of_curve (dir_comp b (B.isIsometricEmbedding_restrictOpens (h := ⟨g (γ 0)⟩) h.ahead) (hg' b γ hγ h2))
  obtain ⟨y₀, hy₀⟩ := h2 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨y₁, hy₁⟩ := h2 1 ⟨zero_le_one, le_rfl⟩
  have e0 : g (γ 0) = y₀ := by rw [← hy₀, hg]
  have e1 : g (γ 1) = y₁ := by rw [← hy₁, hg]
  change (dirC b D).le ⊤ ((g (γ 0) : h.ahead) : N) ((g (γ 1) : h.ahead) : N) at hδ
  rw [e0, e1] at hδ
  obtain ⟨x, hx⟩ := h1
  obtain ⟨w, -, hw⟩ := h.eq_iff.1 (hx.trans hy₁.symm)
  obtain ⟨w₀, hw₀⟩ := h.mem_range_of_le y₀.2 hδ ⟨w, congrArg Subtype.val hw⟩
  exact ⟨j w₀, by rw [h.agree, ← hy₀]; exact congrArg _ (Subtype.ext hw₀)⟩

/-- A causal curve of `X` with its two ends in `M` is in `M`. -/
theorem mem_of_ends {γ : ℝ → h.Space} (hγ : h.str.IsCurveV (KLe (-1)) γ) (h0 : γ 0 ∈ range h.fromM) (h1 : γ 1 ∈ range h.fromM) :
    ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ range h.fromM := by
  have key : ∀ δ : ℝ → h.Space, dir b (h.str.IsCurveV (KLe (-1))) δ → δ 1 ∈ range h.fromM → ∀ s ∈ Icc (0 : ℝ) 1, δ s ∈ range h.fromM := fun δ hδ h1 s hs =>
    mem_of_later (fun _ => dir_continuousOn b) h.emb₁.isOpenEmbedding.isOpen_range h.emb₂.isOpenEmbedding.isOpen_range h.cover h.first_of_later
      (curveOver_dir b hδ) hs ⟨zero_le_one, le_rfl⟩ hs.2 h1
  cases b
  · intro s hs
    have := key (fun t => γ (1 - t)) (by show h.str.IsCurveV _ _; simpa using hγ) (by simpa using h0) (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simpa using this
  · exact key γ hγ h1

/-- **Every inextendible causal curve of `X` meets every Cauchy surface of `M`.** -/
theorem meets [T2Space M] {S' : Set M} (hS' : IsCauchySurfaceV A S') {I : Set ℝ} {c : ℝ → h.Space}
    (hc : IsInextendibleFor (dir b (h.str.IsCurveV (KLe (-1)))) I c) : (c '' I ∩ h.fromM '' S').Nonempty := by
  haveI := h.t2Space
  have o₁ := h.emb₁.isOpenEmbedding.isOpen_range
  have o₂ := h.emb₂.isOpenEmbedding.isOpen_range
  have hsub : ∀ {J : Set ℝ}, J.OrdConnected → ∀ a ∈ J, ∀ b ∈ J, a < b → ∀ s ∈ Icc (0 : ℝ) 1, a + (b - a) * s ∈ J := fun hJ a ha b hb hab s hs =>
    hJ.out ha hb ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  by_cases hne : {t ∈ I | c t ∈ range h.fromM}.Nonempty
  · -- the part of the curve in `M`
    obtain ⟨g, hg, hg'⟩ := exists_inverse h.emb₁
    set I₁ := {t ∈ I | c t ∈ range h.fromM} with hI₁
    have hgc : ∀ t ∈ I₁, h.fromM (g (c t)) = c t := fun t ht => by obtain ⟨x, hx⟩ := ht.2; rw [← hx, hg]
    have ho : I₁.OrdConnected := ⟨fun x hx y hy z hz => ⟨hc.1.2.1.out hx.1 hy.1 hz,
      mem_of_later (fun _ => dir_continuousOn b) o₁ o₂ h.cover h.first_of_later hc.1 (hc.1.2.1.out hx.1 hy.1 hz) hy.1 hz.2 hy.2⟩⟩
    have hc₁ : CurveOver (dir b (A.IsCurveV (KLe (-1)))) I₁ (g ∘ c) := ⟨hne, ho, fun a ha b' hb hab =>
      hg' b _ (hc.1.2.2 a ha.1 b' hb.1 hab) fun s hs => (hsub ho a ha b' hb hab s hs).2⟩
    have hin : IsInextendibleFor (dir b (A.IsCurveV (KLe (-1)))) I₁ (g ∘ c) := by
      refine ⟨hc₁, ?_⟩
      rintro ⟨I', c', k1, ⟨φ, p1, p2, p3, p4⟩, t', ht', k3⟩
      obtain ⟨t, ht, ht2, e⟩ := inextendible_first (fun _ => dir_continuousOn b) (fun _ _ => dir_congr b)
        (fun I c t₀ ht₀ hP ho h₁ h₂ => curveOver_concat (by norm_num) b ht₀ (fun hi => by
          obtain ⟨y, hy⟩ := hP.2
          exact h.particles.restrictOpens.not_isInteraction y ((isInteraction_iff_of_embedding h.emb₂ y).2 (hy ▸ hi))) ho h₁ h₂)
        o₁ o₂ h.cover h.first_of_later hc (curveOver_comp b h.emb₁ k1) (fun t _ => mem_range_self _) p1 p2 p3
        (fun t ht ht2 => by show h.fromM (c' (φ t)) = c t; rw [p4 t ⟨ht, ht2⟩]; exact hgc t ⟨ht, ht2⟩) ht' hne
      exact k3 t ⟨ht, ht2⟩ (h.emb₁.injective (e.trans (hgc t ⟨ht, ht2⟩).symm))
    obtain ⟨x, ⟨t, ht, rfl⟩, hx⟩ := (meets_dir b).1 hS'.2.2 I₁ _ hin
    exact ⟨c t, ⟨t, ht.1, rfl⟩, _, hx, hgc t ht⟩
  · -- the curve is in `N⁺ ∖ f(U)`: it goes on in the past
    exfalso
    have hnM : ∀ t ∈ I, c t ∉ range h.fromM := fun t ht h1 => hne ⟨t, ht, h1⟩
    have hN : ∀ t ∈ I, c t ∈ range h.fromN := fun t ht => (h.cover.ge (mem_univ (c t))).resolve_left (hnM t ht)
    obtain ⟨g, hg, hg'⟩ := exists_inverse h.emb₂
    haveI hneN : Nonempty h.ahead := let ⟨t, ht⟩ := hc.1.1; let ⟨y, _⟩ := hN t ht; ⟨y⟩
    have hval := B.isIsometricEmbedding_restrictOpens h.ahead
    have hgc : ∀ t ∈ I, h.fromN (g (c t)) = c t := fun t ht => by obtain ⟨x, hx⟩ := hN t ht; rw [← hx, hg]
    have hc₂ : CurveOver (dir b ((B.restrictOpens h.ahead).IsCurveV (KLe (-1)))) I (g ∘ c) := ⟨hc.1.1, hc.1.2.1, fun a ha b' hb hab =>
      hg' b _ (hc.1.2.2 a ha b' hb hab) fun s hs => hN _ (hsub hc.1.2.1 a ha b' hb hab s hs)⟩
    have hF : ∀ t ∈ I, ((g (c t) : h.ahead) : N) ∈ (dirC b D).Iplus ⊤ (surf S j f) := fun t ht => (g (c t)).2.resolve_left fun ⟨w, hw⟩ =>
      hnM t ht ⟨j w, by rw [h.agree, ← hgc t ht]; exact congrArg _ (Subtype.ext hw)⟩
    obtain ⟨I', c', ⟨k1, ⟨φ, p1, p2, p3, p4⟩, t', ht', k3⟩, k4⟩ := exists_extension_after h.sides.1 h.sides.2 h.rough.2
      (h.curveOver_iff.1 (curveOver_comp b hval hc₂)) hF
    obtain ⟨g₂, hg₂, hg₂'⟩ := exists_inverse hval
    have hr : ∀ t ∈ I', c' t ∈ range (Subtype.val : h.ahead → N) := fun t ht => ⟨⟨_, h.surf_union_subset (k4 t ht)⟩, rfl⟩
    have hg₂c : ∀ t ∈ I', ((g₂ (c' t) : h.ahead) : N) = c' t := fun t ht => by obtain ⟨x, hx⟩ := hr t ht; rw [← hx, hg₂]
    have k1' := h.curveOver_iff.2 k1
    have hc₃ : CurveOver (dir b ((B.restrictOpens h.ahead).IsCurveV (KLe (-1)))) I' (g₂ ∘ c') := ⟨k1'.1, k1'.2.1, fun a ha b' hb hab =>
      hg₂' b _ (k1'.2.2 a ha b' hb hab) fun s hs => hr _ (hsub k1'.2.1 a ha b' hb hab s hs)⟩
    refine hc.2 ⟨I', _, curveOver_comp b h.emb₂ hc₃, ⟨φ, p1, p2, p3, fun t ht => ?_⟩, t', ht', fun t ht e => ?_⟩
    · show h.fromN (g₂ (c' (φ t))) = c t
      rw [p4 t ht]
      show h.fromN (g₂ ((g (c t) : h.ahead) : N)) = c t
      rw [hg₂, hgc t ht]
    · have e' : h.fromN (g₂ (c' t')) = c t := e
      rw [← hgc t ht] at e'
      refine k3 t ht ?_
      rw [← hg₂c t' ht', h.emb₂.injective e']; rfl

/-- The image in `X` of a closed set of `M` that has no point after `S`, except on `S`, is closed. -/
theorem isClosed_image {S' : Set M} (hcl : IsClosed S') (hS' : ∀ x ∈ S', x ∈ reached b A S → x ∈ S) :
    IsClosed (h.fromM '' S') := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  rcases h.cover.ge (mem_univ z) with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · have hx : x ∉ S' := fun hx => hz ⟨x, hx, rfl⟩
    refine mem_of_superset (h.emb₁.isOpenEmbedding.isOpenMap.image_mem_nhds (hcl.isOpen_compl.mem_nhds hx)) ?_
    rintro _ ⟨x', hx', rfl⟩ ⟨x'', hx'', e⟩
    exact hx' (h.emb₁.injective e ▸ hx'')
  · by_cases hy : (y : N) ∈ range f
    · obtain ⟨w, hw⟩ := hy
      have e : h.fromN y = h.fromM (j w) := by rw [h.agree]; exact congrArg _ (Subtype.ext hw.symm)
      rw [e] at hz ⊢
      have hx : j w ∉ S' := fun hx => hz ⟨_, hx, rfl⟩
      refine mem_of_superset (h.emb₁.isOpenEmbedding.isOpenMap.image_mem_nhds (hcl.isOpen_compl.mem_nhds hx)) ?_
      rintro _ ⟨x', hx', rfl⟩ ⟨x'', hx'', e⟩
      exact hx' (h.emb₁.injective e ▸ hx'')
    · have hyF : (y : N) ∈ (dirC b D).Iplus ⊤ (surf S j f) := y.2.resolve_left hy
      refine mem_of_superset (h.emb₂.isOpenEmbedding.isOpenMap.image_mem_nhds (continuous_subtype_val.continuousAt.preimage_mem_nhds
        (h.sides.2.isOpen_future.mem_nhds hyF))) ?_
      rintro _ ⟨y', hy', rfl⟩ ⟨x, hx, e⟩
      obtain ⟨w, rfl, rfl⟩ := h.eq_iff.1 e
      exact disjoint_left.1 h.sides.2.disjoint_future ⟨w, hS' _ hx (h.reached_of_after hy'), rfl⟩ hy'

/-- **A Cauchy surface of `M`, not after `S`, is a Cauchy surface of `X`.** -/
theorem isCauchySurfaceV_image [T2Space M] {S' : Set M} (hS' : IsCauchySurfaceV A S')
    (hle : ∀ x ∈ S', x ∈ reached b A S → x ∈ S) : IsCauchySurfaceV h.str (h.fromM '' S') := by
  refine ⟨?_, ?_, (meets_dir b).2 fun I c hc => h.meets hS' hc⟩
  · have hcl := h.isClosed_image hS'.1.1 hle
    obtain ⟨ψ, h1, h2, h3⟩ := h.emb₁
    rw [← h2] at hcl ⊢
    exact h3.isSpacelikeSurface_image (fun x _ => h1 ▸ mem_univ x) hS'.1 hcl
  · intro γ hγ _ h0 h1 ⟨s, hs, hne⟩
    have hm := h.mem_of_ends hγ (image_subset_range _ _ h0) (image_subset_range _ _ h1)
    obtain ⟨g, hg, hg'⟩ := exists_inverse h.emb₁
    have hgm : ∀ {z}, z ∈ h.fromM '' S' → g z ∈ S' := by rintro _ ⟨x, hx, rfl⟩; rw [hg]; exact hx
    refine hS'.2.1 (g ∘ γ) (hg' true γ hγ hm) (fun _ _ => trivial) (hgm h0) (hgm h1) ⟨s, hs, fun e => hne ?_⟩
    obtain ⟨x, hx⟩ := hm s hs
    obtain ⟨x₀, hx₀⟩ := hm 0 ⟨le_rfl, zero_le_one⟩
    have e' : g (γ s) = g (γ 0) := e
    rw [← hx, ← hx₀, hg, hg] at e'
    rw [← hx, ← hx₀, e']

end IsExtensionData

end Data

/-! ## 5. A Cauchy surface of `M` is one of a causally convex open part, when every causal curve has the clause -/

section Restrict

theorem ordConnected_Icc_union {I : Set ℝ} (hI : I.OrdConnected) (hn : I.Nonempty) (hb : BddBelow I) {a : ℝ} : (Icc a (sInf I) ∪ I).OrdConnected := by
  refine ⟨fun x hx y hy z hz => ?_⟩
  rcases le_or_gt z (sInf I) with h | h
  · rcases hx with hx | hx
    · exact Or.inl ⟨hx.1.trans hz.1, h⟩
    · exact Or.inr (le_antisymm hz.1 (h.trans (csInf_le hb hx)) ▸ hx)
  · obtain ⟨w, hw, hwz⟩ := exists_lt_of_csInf_lt hn h
    rcases hy with hy | hy
    · exact absurd (hz.2.trans hy.2) (not_le.2 h)
    · exact Or.inr (hI.out hw hy ⟨hwz.le, hz.2⟩)

variable {M : Type*} [TopologicalSpace M] {C : Causal.Causality M} {W : Opens M}

/-- A causal curve through a non-decreasing change of parameter whose image is an interval. -/
theorem causalCurveIn_comp_monotoneOn {J K : Set ℝ} {γ : ℝ → M} (hγ : C.CausalCurveIn W J γ) {Φ : ℝ → ℝ} (hK : K.Nonempty) (hKo : K.OrdConnected)
    (hΦ : MonotoneOn Φ K) (hΦo : (Φ '' K).OrdConnected) (hm : MapsTo Φ K J) : C.CausalCurveIn W K (γ ∘ Φ) := by
  refine ⟨hK, hKo, fun a ha b hb => ⟨fun t ht => hγ.mem (hm (hKo.out ha hb ht)), fun t ht N hN htN => ?_⟩⟩
  have hsub : ∀ s ∈ Icc a b, s ∈ K := fun s hs => hKo.out ha hb hs
  have hval : ∀ s ∈ Icc a b, Φ s ∈ Icc (Φ a) (Φ b) := fun s hs => ⟨hΦ ha (hsub s hs) hs.1, hΦ (hsub s hs) hb hs.2⟩
  obtain ⟨l, r, hl, hr, hrel⟩ := (hγ.curve _ (hm ha) _ (hm hb)).rel (Φ t) (hval t ht) N hN htN
  obtain ⟨l', hl', h1⟩ : ∃ l' < t, ∀ s ∈ Icc a b, l' < s → l < Φ s := by
    by_cases h : ∀ s ∈ Icc a b, l < Φ s
    · exact ⟨t - 1, by linarith, fun s hs _ => h s hs⟩
    push Not at h
    obtain ⟨s₁, hs₁, h2⟩ := h
    obtain ⟨w, hw1, hw2⟩ := exists_between hl
    obtain ⟨v, hv, rfl⟩ := hΦo.out (mem_image_of_mem Φ (hsub s₁ hs₁)) (mem_image_of_mem Φ (hsub t ht)) ⟨h2.trans hw1.le, hw2.le⟩
    exact ⟨v, lt_of_not_ge fun h3 => absurd (hΦ (hsub t ht) hv h3) (not_le.2 hw2), fun s hs h3 => hw1.trans_le (hΦ hv (hsub s hs) h3.le)⟩
  obtain ⟨r', hr', h2⟩ : ∃ r' > t, ∀ s ∈ Icc a b, s < r' → Φ s < r := by
    by_cases h : ∀ s ∈ Icc a b, Φ s < r
    · exact ⟨t + 1, by linarith, fun s hs _ => h s hs⟩
    push Not at h
    obtain ⟨s₁, hs₁, h2⟩ := h
    obtain ⟨w, hw1, hw2⟩ := exists_between hr
    obtain ⟨v, hv, rfl⟩ := hΦo.out (mem_image_of_mem Φ (hsub t ht)) (mem_image_of_mem Φ (hsub s₁ hs₁)) ⟨hw1.le, hw2.le.trans h2⟩
    exact ⟨v, lt_of_not_ge fun h3 => absurd (hΦ hv (hsub t ht) h3) (not_le.2 hw1), fun s hs h3 => (hΦ (hsub s hs) hv h3.le).trans_lt hw2⟩
  refine ⟨l', r', hl', hr', fun s hs s' hs' h3 h4 h5 => ?_⟩
  rcases (hΦ (hsub s hs) (hsub s' hs') h4.le).eq_or_lt with e | e
  · show C.le N (γ (Φ s)) (γ (Φ s'))
    rw [← e]
    refine C.le_refl ?_
    rcases lt_trichotomy (Φ s) (Φ t) with h | h | h
    · exact C.le_mem_left (hrel _ (hval s hs) _ (hval t ht) (h1 s hs h3) h hr)
    · rw [h]; exact htN
    · exact C.le_mem_right (hrel _ (hval t ht) _ (hval s hs) hl h (h2 s hs (h4.trans h5)))
  · exact hrel _ (hval s hs) _ (hval s' hs') (h1 s hs h3) e (h2 s' hs' h5)

/-- **A causal curve that lies on another one goes on along it, in the past**, as far as a given earlier point of the other one. -/
theorem exists_extension_along {I J : Set ℝ} {c γ : ℝ → M} (hγ : C.CausalCurveIn ⊤ J γ) (hI : I.Nonempty) (hIo : I.OrdConnected) {φ : ℝ → ℝ}
    (hφ : MonotoneOn φ I) (hφJ : MapsTo φ I J) (hφo : (φ '' I).OrdConnected) (hφc : ∀ t ∈ I, γ (φ t) = c t) {t₁ : ℝ} (ht₁ : t₁ ∈ J) (hlt : ∀ t ∈ I, t₁ ≤ φ t) :
    ∃ (K : Set ℝ) (d : ℝ → M), C.CausalCurveIn ⊤ K d ∧ (∃ ψ : ℝ → ℝ, StrictMonoOn ψ I ∧ MapsTo ψ I K ∧ (ψ '' I).OrdConnected ∧ ∀ t ∈ I, d (ψ t) = c t) ∧
      (∃ u ∈ K, d u = γ t₁) ∧ ∀ u ∈ K, ∃ v ∈ J, t₁ ≤ v ∧ (∃ t ∈ I, v ≤ φ t) ∧ d u = γ v := by
  classical
  set L := Real.arctan '' I with hL
  have hLn : L.Nonempty := hI.image _
  have hLo : L.OrdConnected := by
    refine ⟨?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ z hz
    have h1 : z ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨(Real.neg_pi_div_two_lt_arctan x).trans_le hz.1, hz.2.trans_lt (Real.arctan_lt_pi_div_two y)⟩
    have e : Real.arctan (Real.tan z) = z := Real.arctan_tan h1.1 h1.2
    refine ⟨Real.tan z, hIo.out hx hy ⟨Real.arctan_strictMono.le_iff_le.1 (by rw [e]; exact hz.1), Real.arctan_strictMono.le_iff_le.1 (by rw [e]; exact hz.2)⟩, e⟩
  have hLb : BddBelow L := ⟨-(Real.pi / 2), by rintro _ ⟨x, -, rfl⟩; exact (Real.neg_pi_div_two_lt_arctan x).le⟩
  have hPn : (φ '' I).Nonempty := hI.image _
  have hPb : BddBelow (φ '' I) := ⟨t₁, by rintro _ ⟨x, hx, rfl⟩; exact hlt x hx⟩
  set α := sInf L with hα
  set m := sInf (φ '' I) with hm
  have htm : t₁ ≤ m := le_csInf hPn (by rintro _ ⟨x, hx, rfl⟩; exact hlt x hx)
  set Φ : ℝ → ℝ := fun u => if u ∈ L then φ (Real.tan u) else m + (u - α) with hΦ
  have hΦ1 : ∀ t ∈ I, Φ (Real.arctan t) = φ t := fun t ht => by simp only [hΦ]; rw [if_pos (mem_image_of_mem _ ht), Real.tan_arctan]
  set K : Set ℝ := Icc (α - (m - t₁)) α ∪ L with hK
  have hKo : K.OrdConnected := ordConnected_Icc_union hLo hLn hLb
  have hΦα : Φ α = m := by
    by_cases h : α ∈ L
    · obtain ⟨t, ht, h1⟩ := h
      rw [← h1, hΦ1 t ht]
      refine le_antisymm (le_csInf hPn ?_) (csInf_le hPb (mem_image_of_mem _ ht))
      rintro _ ⟨x, hx, rfl⟩
      exact hφ ht hx (Real.arctan_strictMono.le_iff_le.1 (h1.trans_le (csInf_le hLb (mem_image_of_mem _ hx))))
    · simp only [hΦ]; rw [if_neg h]; ring
  have hΦlow : ∀ u ≤ α, Φ u = m + (u - α) := fun u hu => by
    rcases hu.eq_or_lt with e | e
    · rw [e, hΦα]; ring
    · simp only [hΦ]; rw [if_neg fun h => absurd (csInf_le hLb h) (not_le.2 e)]
  have hΦmono : MonotoneOn Φ K := by
    rintro u hu v hv huv
    rcases le_or_gt v α with h | h
    · rw [hΦlow u (huv.trans h), hΦlow v h]; linarith
    have hvL : v ∈ L := hv.resolve_left fun h1 => absurd h1.2 (not_le.2 h)
    obtain ⟨y, hy, rfl⟩ := hvL
    rw [hΦ1 y hy]
    rcases le_or_gt u α with h1 | h1
    · rw [hΦlow u h1]; linarith [csInf_le hPb (mem_image_of_mem φ hy)]
    · obtain ⟨x, hx, rfl⟩ := hu.resolve_left fun h2 => absurd h2.2 (not_le.2 h1)
      rw [hΦ1 x hx]; exact hφ hx hy (Real.arctan_strictMono.le_iff_le.1 huv)
  have himg : Φ '' K = Icc t₁ m ∪ φ '' I := by
    ext w
    constructor
    · rintro ⟨u, hu | ⟨x, hx, rfl⟩, rfl⟩
      · rw [hΦlow u hu.2]; exact Or.inl ⟨by linarith [hu.1], by linarith [hu.2]⟩
      · rw [hΦ1 x hx]; exact Or.inr (mem_image_of_mem _ hx)
    · rintro (hw | ⟨x, hx, rfl⟩)
      · refine ⟨α + (w - m), Or.inl ⟨by linarith [hw.1], by linarith [hw.2]⟩, ?_⟩
        rw [hΦlow _ (by linarith [hw.2])]; ring
      · exact ⟨Real.arctan x, Or.inr (mem_image_of_mem _ hx), hΦ1 x hx⟩
  obtain ⟨t₂, ht₂⟩ := hI
  have hKJ : ∀ w ∈ Icc t₁ m ∪ φ '' I, w ∈ J ∧ t₁ ≤ w ∧ ∃ t ∈ I, w ≤ φ t := by
    rintro w (hw | ⟨x, hx, rfl⟩)
    · have h1 := hw.2.trans (csInf_le hPb (mem_image_of_mem φ ht₂))
      exact ⟨hγ.ordConnected.out ht₁ (hφJ ht₂) ⟨hw.1, h1⟩, hw.1, t₂, ht₂, h1⟩
    · exact ⟨hφJ hx, hlt x hx, x, hx, le_rfl⟩
  refine ⟨K, γ ∘ Φ, causalCurveIn_comp_monotoneOn hγ (hLn.mono subset_union_right) hKo hΦmono (himg ▸ ordConnected_Icc_union hφo hPn hPb)
    (fun u hu => (hKJ _ (himg ▸ mem_image_of_mem Φ hu)).1), ⟨Real.arctan, Real.arctan_strictMono.strictMonoOn _, fun t ht => Or.inr (mem_image_of_mem _ ht), hLo,
    fun t ht => by show γ (Φ _) = _; rw [hΦ1 t ht]; exact hφc t ht⟩, ⟨α - (m - t₁), Or.inl ⟨le_rfl, by linarith⟩, ?_⟩, fun u hu => ?_⟩
  · show γ (Φ _) = _; rw [hΦlow _ (by linarith)]; congr 1; ring
  · obtain ⟨h1, h2, h3⟩ := hKJ _ (himg ▸ mem_image_of_mem Φ hu)
    exact ⟨_, h1, h2, h3, rfl⟩

/-- **A Cauchy surface of `M` is a Cauchy surface of a causally convex open part that contains it.** -/
theorem isCauchySurfaceOn_of_convex [T1Space M] [SecondCountableTopology M] {S : Set M} (hS : C.IsCauchySurface S) {O : Opens M}
    (hO : C.CausallyConvexIn (O : Set M) ⊤) (hSO : S ⊆ O) {I : Set ℝ} {c : ℝ → M} (hc : C.Inextensible O I c) : (c '' I ∩ S).Nonempty := by
  have hcT : C.CausalCurveIn ⊤ I c := ⟨hc.1.nonempty, hc.1.ordConnected, fun a ha b hb => (hc.1.curve a ha b hb).mono_opens C.isRelFamily_le le_top⟩
  obtain ⟨J, γ, φ, hγ, h1, h2, h3, h4⟩ := exists_inextensible_monotone_of_t1_secondCountable hcT
  obtain ⟨_, ⟨⟨u, hu, rfl⟩, huS⟩, -⟩ := hS J γ hγ
  by_contra hn
  have hnew : ∀ t ∈ I, γ u ≠ c t := fun t ht e => hn ⟨c t, mem_image_of_mem c ht, e ▸ huS⟩
  have hu' : u ∉ φ '' I := by rintro ⟨t, ht, rfl⟩; exact hnew t ht (h4 t ht)
  have hdi : ∀ {x y z : M}, x ∈ O → z ∈ O → C.le ⊤ x y → C.le ⊤ y z → y ∈ O := fun hx hz hxy hyz => hO.2 _ hx _ hz ⟨⟨_, rfl, hyz⟩, ⟨_, rfl, hxy⟩⟩
  obtain ⟨t₀, ht₀⟩ := hc.1.nonempty
  rcases le_total u (φ t₀) with h | h
  · have hlt : ∀ t ∈ I, u ≤ φ t := fun t ht => by
      by_contra h5
      exact hu' (h3.out (mem_image_of_mem φ ht) (mem_image_of_mem φ ht₀) ⟨(not_le.1 h5).le, h⟩)
    obtain ⟨K, d, k1, k2, ⟨w, hw, hwd⟩, k4⟩ := exists_extension_along hγ.1 hc.1.nonempty hc.1.ordConnected h1 h2 h3 h4 hu hlt
    refine hc.2 ⟨K, d, ⟨k1.nonempty, k1.ordConnected, fun a ha b hb => (k1.curve a ha b hb).restrict le_rfl le_rfl le_top fun x hx => ?_⟩, k2, w, hw, fun t ht => hwd ▸ hnew t ht⟩
    obtain ⟨v, hv, hv1, ⟨t, ht, hv2⟩, e⟩ := k4 x (k1.ordConnected.out ha hb hx)
    rw [e]
    exact hdi (hSO huS) (hc.1.mem ht) (hγ.1.le_of_le hu hv hv1) (h4 t ht ▸ hγ.1.le_of_le hv (h2 ht) hv2)
  · have hlt : ∀ t ∈ I, φ t ≤ u := fun t ht => by
      by_contra h5
      exact hu' (h3.out (mem_image_of_mem φ ht₀) (mem_image_of_mem φ ht) ⟨h, (not_le.1 h5).le⟩)
    have hneg : ∀ {t : ℝ}, t ∈ -I → -t ∈ I := fun ht => ht
    obtain ⟨K, d, k1, k2, ⟨w, hw, hwd⟩, k4⟩ := exists_extension_along (C := C.dual) (I := -I) (J := -J) (c := fun t => c (-t)) (γ := fun t => γ (-t)) (φ := fun t => -φ (-t)) (t₁ := -u)
      hγ.1.reverse hc.1.reverse.nonempty hc.1.reverse.ordConnected (fun a ha b hb hab => neg_le_neg (h1 (hneg hb) (hneg ha) (neg_le_neg hab)))
      (fun t ht => by show -(-φ (-t)) ∈ J; rw [neg_neg]; exact h2 (hneg ht)) ⟨by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ z hz
        obtain ⟨v, hv, hv2⟩ := h3.out (mem_image_of_mem φ (hneg hy)) (mem_image_of_mem φ (hneg hx)) (⟨by linarith [hz.2], by linarith [hz.1]⟩ : -z ∈ Icc (φ (-y)) (φ (-x)))
        exact ⟨-v, by simpa using hv, by show -φ (- -v) = z; rw [neg_neg, hv2, neg_neg]⟩⟩
      (fun t ht => by show γ (- -φ (-t)) = _; rw [neg_neg]; exact h4 _ (hneg ht)) (by simpa using hu) (fun t ht => neg_le_neg (hlt _ (hneg ht)))
    refine hc.2 (Causal.Causality.Extensible.of_dual_reverse ⟨K, d, ⟨k1.nonempty, k1.ordConnected, fun a ha b hb => (k1.curve a ha b hb).restrict le_rfl le_rfl le_top fun x hx => ?_⟩, k2, w, hw,
      fun t ht => by rw [hwd]; show γ (- -u) ≠ _; rw [neg_neg]; exact hnew _ (hneg ht)⟩)
    obtain ⟨v, hv, hv1, ⟨t, ht, hv2⟩, e⟩ := k4 x (k1.ordConnected.out ha hb hx)
    rw [e]
    have h5 := hγ.1.le_of_le (s := φ (-t)) (s' := -v) (h2 (hneg ht)) hv (by linarith)
    rw [h4 _ (hneg ht)] at h5
    exact hdi (hc.1.mem (hneg ht)) (hSO huS) h5 (hγ.1.le_of_le hv hu (by linarith))

end Restrict

/-! ## 6. What is reached from a Cauchy surface is closed -/

section Closed

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {S : Set M}

theorem reached_true (hV : ∀ γ, A.IsCurve (KLe (-1)) γ → A.IsCurveV (KLe (-1)) γ) : reached true A S = {y | ∃ s ∈ S, (leCausality A).le ⊤ s y} := by
  ext y
  constructor
  · rintro ⟨γ, hγ, h0, h1⟩
    exact ⟨γ 0, h0, (le_iff (by norm_num)).2 ⟨γ, IsCurveV.isCurve hγ, fun _ _ => trivial, rfl, h1⟩⟩
  · rintro ⟨s, hs, h⟩
    obtain ⟨γ, hγ, -, h0, h1⟩ := (le_iff (by norm_num)).1 h
    exact ⟨γ, hV γ hγ, h0.symm ▸ hs, h1⟩

theorem reached_false (hV : ∀ γ, A.IsCurve (KLe (-1)) γ → A.IsCurveV (KLe (-1)) γ) : reached false A S = {y | ∃ s ∈ S, (leCausality A).le ⊤ y s} := by
  ext y
  constructor
  · rintro ⟨γ, hγ, h0, h1⟩
    exact ⟨γ 0, h0, (le_iff (by norm_num)).2 ⟨_, IsCurveV.isCurve hγ, fun _ _ => trivial, by simpa using h1, by simp⟩⟩
  · rintro ⟨s, hs, h⟩
    obtain ⟨γ, hγ, -, h0, h1⟩ := (le_iff (by norm_num)).1 h
    refine ⟨fun t => γ (1 - t), ?_, by simpa using h1.symm ▸ hs, by simpa using h0⟩
    show A.IsCurveV _ _
    simpa using hV γ hγ

/-- A Cauchy surface of `M` is one of `leCausality A`, when every causal curve has the clause at the interactions. -/
theorem isCauchySurface_leCausality (hV : ∀ γ, A.IsCurve (KLe (-1)) γ → A.IsCurveV (KLe (-1)) γ) (hS : IsCauchySurfaceV A S) :
    (leCausality A).IsCauchySurface S := fun I c hc => by
  have e : A.IsCurveV (KLe (-1)) = A.IsCurve (KLe (-1)) := funext fun γ => propext ⟨fun h => h.isCurve, hV γ⟩
  refine hS.existsUnique ?_
  rw [e, isInextendibleFor_iff]
  exact (inextensible_iff (by norm_num)).1 hc

/-- A point between two points of `S` is in `S`. -/
theorem mem_of_between (hV : ∀ γ, A.IsCurve (KLe (-1)) γ → A.IsCurveV (KLe (-1)) γ) (hS : IsCauchySurfaceV A S) {s y s' : M} (hs : s ∈ S) (hs' : s' ∈ S)
    (h1 : (leCausality A).le ⊤ s y) (h2 : (leCausality A).le ⊤ y s') : y ∈ S := by
  obtain ⟨γ₁, hγ₁, -, h10, h11⟩ := (le_iff (by norm_num)).1 h1
  obtain ⟨γ₂, hγ₂, -, h20, h21⟩ := (le_iff (by norm_num)).1 h2
  have h3 := CauchyPrinted.isCurve_concat (isKInvariant_kle (-1)) (isLocTrans_kle_of_nonpos (by norm_num)) hγ₁ hγ₂ (h11.trans h20.symm)
  by_contra hy
  refine hS.2.1 _ (hV _ h3) (fun _ _ => trivial) (by rw [concatPath_zero, h10]; exact hs) (by rw [concatPath_one, h21]; exact hs') ⟨1 / 2, by norm_num, ?_⟩
  rw [concatPath_half, concatPath_zero, h11, h10]
  rintro rfl; exact hy hs

variable [T2Space M] [SecondCountableTopology M]

/-- Every point is before or after a Cauchy surface. -/
theorem before_or_after (hV : ∀ γ, A.IsCurve (KLe (-1)) γ → A.IsCurveV (KLe (-1)) γ) (hS : IsCauchySurfaceV A S) (x : M) :
    (∃ s ∈ S, (leCausality A).le ⊤ x s) ∨ ∃ s ∈ S, (leCausality A).le ⊤ s x := by
  obtain ⟨J, γ, hγ, hsub⟩ := Causal.Causality.exists_inextensible_of_t1_secondCountable (C := leCausality A) (W := ⊤) (I := {(0 : ℝ)}) (c := fun _ => x)
    ⟨singleton_nonempty _, ordConnected_singleton, fun _ _ _ _ => Causal.Causality.causalCurveOn_const trivial⟩
  obtain ⟨t, ht, hx⟩ := hsub ⟨0, rfl, rfl⟩
  have hx : γ t = x := hx
  obtain ⟨_, ⟨⟨u, hu, rfl⟩, huS⟩, -⟩ := isCauchySurface_leCausality hV hS J γ hγ
  rcases le_total t u with h | h
  · exact Or.inl ⟨_, huS, hx ▸ hγ.1.le_of_le ht hu h⟩
  · exact Or.inr ⟨_, huS, hx ▸ hγ.1.le_of_le hu ht h⟩

/-- **A causal curve that does not meet `S` stays on one side.** -/
theorem before_iff_of_le (hV : ∀ γ, A.IsCurve (KLe (-1)) γ → A.IsCurveV (KLe (-1)) γ) (hS : IsCauchySurfaceV A S) {N : Opens M} (hN : Disjoint (N : Set M) S)
    {y z : M} (h : (leCausality A).le N y z) : (∃ s ∈ S, (leCausality A).le ⊤ y s) ↔ ∃ s ∈ S, (leCausality A).le ⊤ z s := by
  have hT := (leCausality A).le_mono le_top h
  refine ⟨fun ⟨s, hs, h1⟩ => ?_, fun ⟨s, hs, h1⟩ => ⟨s, hs, (leCausality A).le_trans hT h1⟩⟩
  obtain ⟨c, hc, rfl, rfl⟩ := ((Causal.Causality.causallyArcConnectedOn_iff.1 (CollisionCauchy.causallyArcConnected (A := A))) N le_top y z).1 h
  have hc1 := hc.causalCurveIn_Icc zero_le_one
  have hcT : (leCausality A).CausalCurveIn ⊤ (Icc 0 1) c := ⟨hc1.nonempty, hc1.ordConnected, fun a ha b hb => (hc1.curve a ha b hb).mono_opens (leCausality A).isRelFamily_le le_top⟩
  obtain ⟨J, γ, φ, hγ, k1, k2, k3, k4⟩ := exists_inextensible_monotone_of_t1_secondCountable hcT
  obtain ⟨_, ⟨⟨u, hu, rfl⟩, huS⟩, -⟩ := isCauchySurface_leCausality hV hS J γ hγ
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rcases le_total (φ 1) u with h2 | h2
  · exact ⟨_, huS, k4 1 i1 ▸ hγ.1.le_of_le (k2 i1) hu h2⟩
  rcases le_total u (φ 0) with h3 | h3
  · have h4 : (leCausality A).le ⊤ (γ u) (c 0) := k4 0 i0 ▸ hγ.1.le_of_le hu (k2 i0) h3
    exact absurd (mem_of_between hV hS huS hs h4 h1) fun h5 => disjoint_left.1 hN (hc.mem 0 i0) h5
  · obtain ⟨v, hv, rfl⟩ := k3.out (mem_image_of_mem φ i0) (mem_image_of_mem φ i1) ⟨h3, h2⟩
    exact absurd huS (by rw [k4 v hv]; exact fun h5 => disjoint_left.1 hN (hc.mem v hv) h5)

/-- Near a point off `S` which has a neighbourhood with particles only, all is on one side of `S`. -/
theorem side_near_particle (hV : ∀ γ, A.IsCurve (KLe (-1)) γ → A.IsCurveV (KLe (-1)) γ) (hS : IsCauchySurfaceV A S) {W : Opens M}
    (hW : (A.restrictOpens W).IsParticleStructure) {x : M} (hxW : x ∈ W) (hx : x ∉ S) :
    ∀ᶠ y in 𝓝 x, y ∉ S ∧ ((∃ s ∈ S, (leCausality A).le ⊤ y s) ↔ ∃ s ∈ S, (leCausality A).le ⊤ x s) := by
  set N : Opens M := W ⊓ ⟨Sᶜ, hS.1.1.isOpen_compl⟩ with hN
  haveI hne : Nonempty N := ⟨⟨x, hxW, hx⟩⟩
  have hNS : Disjoint (N : Set M) S := disjoint_left.2 fun y hy hy' => hy.2 hy'
  have hP : (A.restrictOpens N).IsParticleStructure := by
    have h1 := isIsoEmbedding_opensIncl A (inf_le_left : N ≤ W)
    exact CauchyPrinted.isParticleStructure_of_isIsometricEmbedding hW h1
  set D := (A.restrictOpens N).adsParticleCausality hP with hD
  have hrec := (A.restrictOpens N).adsParticleCausality_toPrecausality hP
  obtain ⟨z, hz, -⟩ := (hP.mem_Zminus_inter_Zplus hrec ⟨x, hxW, hx⟩).2 univ univ_mem
  obtain ⟨_, rfl, hz⟩ := hz
  have hle : ∀ y : N, D.lt ⊤ y z → (leCausality A).le N y z := fun y hy => by
    obtain ⟨γ, hγ, -, h0, h1⟩ := (CauchyPrinted.precausality_iff_curveJoin (A := A.restrictOpens N) (by norm_num)).1.1 (D.le_of_lt hy)
    exact (le_iff (by norm_num)).2 ⟨_, (isCurve_restrictOpens_iff (isKInvariant_kle _)).1 hγ, fun s _ => (γ s).2, congrArg Subtype.val h0, congrArg Subtype.val h1⟩
  have hop := N.isOpen.isOpenMap_subtype_val _ (D.isOpen_lt_left ⊤ z)
  filter_upwards [hop.mem_nhds ⟨⟨x, hxW, hx⟩, hz, rfl⟩]
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y.2.2, (before_iff_of_le hV hS hNS (hle y hy)).trans (before_iff_of_le hV hS hNS (hle _ hz)).symm⟩

omit [T2Space M] [SecondCountableTopology M] in
/-- A ball of `ℝ³` without its centre is connected. -/
theorem isPreconnected_punctured (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ) : IsPreconnected (Metric.ball x r \ {x}) := by
  have h1 : IsPreconnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := isPreconnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) _ _
  have h2 : Metric.ball x r \ {x} = (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => x + p.1 • p.2) '' (Ioo 0 r ×ˢ Metric.sphere 0 1) := by
    ext y
    constructor
    · rintro ⟨h3, h4⟩
      have h5 : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 h4)
      refine ⟨(‖y - x‖, ‖y - x‖⁻¹ • (y - x)), ⟨⟨h5, by rwa [mem_ball_iff_norm] at h3⟩, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h5.ne']
      · show x + ‖y - x‖ • ‖y - x‖⁻¹ • (y - x) = y
        rw [smul_smul, mul_inv_cancel₀ h5.ne', one_smul]; abel
    · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      have hu : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
      have h3 : ‖t • u‖ = t := by rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos ht.1]
      refine ⟨by rw [mem_ball_iff_norm, add_sub_cancel_left, h3]; exact ht.2, fun e => ?_⟩
      have e : x + t • u = x := e
      rw [add_eq_left] at e
      rw [e, norm_zero] at h3
      exact ht.1.ne h3
  rw [h2]
  exact (isPreconnected_Ioo.prod h1).image _ (by fun_prop)

omit [T2Space M] [SecondCountableTopology M] in
/-- A causal curve from `x` to a point off a neighbourhood `V` of `x` passes in `V ∖ {x}`. -/
theorem exists_mem_near [T1Space M] {γ : ℝ → M} (hγ : ContinuousOn γ (Icc 0 1)) {V : Set M} (hV : IsOpen V) {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (h0 : γ t₀ ∈ V) (h1 : γ t₁ ∉ V) : ∃ t ∈ Icc (0 : ℝ) 1, γ t ∈ V ∧ γ t ≠ γ t₀ := by
  by_contra hn
  push Not at hn
  obtain ⟨_, ⟨t, ht, rfl⟩, h2, h3⟩ := (isPreconnected_Icc.image γ hγ) V {γ t₀}ᶜ hV isOpen_compl_singleton (by
    rintro _ ⟨t, ht, rfl⟩
    by_cases h : γ t = γ t₀
    · exact Or.inl (h ▸ h0)
    · exact Or.inr h) ⟨_, mem_image_of_mem γ ht₀, h0⟩ ⟨_, mem_image_of_mem γ ht₁, fun h => h1 (by rw [show γ t₁ = γ t₀ from h]; exact h0)⟩
  exact h3 (hn t ht h2)

/-- **Near a point off `S` all is on one side of `S`**, an interaction included: a small ball without its centre is connected. -/
theorem side_near (hV : ∀ γ, A.IsCurve (KLe (-1)) γ → A.IsCurveV (KLe (-1)) γ) (hS : IsCauchySurfaceV A S) (hM : IsTopologicalManifold 3 M)
    (hW : ∀ x, ∀ᶠ y in 𝓝[≠] x, ∃ W : Opens M, y ∈ W ∧ (A.restrictOpens W).IsParticleStructure) {x : M} (hx : x ∉ S) :
    ∀ᶠ y in 𝓝 x, y ∉ S ∧ ((∃ s ∈ S, (leCausality A).le ⊤ y s) ↔ ∃ s ∈ S, (leCausality A).le ⊤ x s) := by
  obtain ⟨e, he⟩ := hM.exists_chart x
  have h1 : ∀ᶠ y in 𝓝 x, y ∉ S ∧ (y ≠ x → ∃ W : Opens M, y ∈ W ∧ (A.restrictOpens W).IsParticleStructure) :=
    (hS.1.1.isOpen_compl.eventually_mem hx).and (eventually_nhdsWithin_iff.1 (hW x))
  have h1' : ∀ᶠ y in 𝓝 (e.symm (e x)), y ∉ S ∧ (y ≠ x → ∃ W : Opens M, y ∈ W ∧ (A.restrictOpens W).IsParticleStructure) := by rw [e.left_inv he]; exact h1
  have h2 : ∀ᶠ z in 𝓝 (e x), z ∈ e.target ∧ e.symm z ∉ S ∧ (e.symm z ≠ x → ∃ W : Opens M, e.symm z ∈ W ∧ (A.restrictOpens W).IsParticleStructure) :=
    (e.open_target.eventually_mem (e.map_source he)).and ((e.continuousAt_symm (e.map_source he)).eventually h1')
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  set V : Set M := e.symm '' Metric.ball (e x) r with hVdef
  have hVo : IsOpen V := e.symm.isOpen_image_of_subset_source Metric.isOpen_ball fun z hz => (h3 z hz).1
  have hxV : x ∈ V := ⟨e x, Metric.mem_ball_self hr, e.left_inv he⟩
  have hV' : V \ {x} = e.symm '' (Metric.ball (e x) r \ {e x}) := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, h4⟩
      exact ⟨z, ⟨hz, fun h5 => h4 (by rw [show z = e x from h5]; exact e.left_inv he)⟩, rfl⟩
    · rintro ⟨z, ⟨hz, h4⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, fun h5 => h4 (by rw [← show e.symm z = x from h5, e.right_inv (h3 z hz).1]; rfl)⟩
  have hpre : IsPreconnected (V \ {x}) := by
    rw [hV']
    exact (isPreconnected_punctured _ _).image _ (e.continuousOn_symm.mono fun z hz => (h3 z hz.1).1)
  have hVS : ∀ y ∈ V, y ∉ S := by rintro _ ⟨z, hz, rfl⟩; exact (h3 z hz).2.1
  have hloc : ∀ y ∈ V \ {x}, ∀ᶠ y' in 𝓝 y, (∃ s ∈ S, (leCausality A).le ⊤ y' s) ↔ ∃ s ∈ S, (leCausality A).le ⊤ y s := by
    rintro y ⟨hy, hyx⟩
    obtain ⟨W, hyW, hWp⟩ : ∃ W : Opens M, y ∈ W ∧ (A.restrictOpens W).IsParticleStructure := by
      obtain ⟨z, hz, rfl⟩ := hy; exact (h3 z hz).2.2 hyx
    exact (side_near_particle hV hS hWp hyW (hVS y hy)).mono fun _ h => h.2
  have hconst : ∀ y ∈ V \ {x}, ∀ y' ∈ V \ {x}, (∃ s ∈ S, (leCausality A).le ⊤ y s) → ∃ s ∈ S, (leCausality A).le ⊤ y' s := by
    intro y hy y' hy' h4
    by_contra h5
    obtain ⟨w, hw, h6, h7⟩ := hpre (interior {w | ∃ s ∈ S, (leCausality A).le ⊤ w s}) (interior {w | ¬ ∃ s ∈ S, (leCausality A).le ⊤ w s}) isOpen_interior isOpen_interior
      (fun w hw => by
        by_cases h : ∃ s ∈ S, (leCausality A).le ⊤ w s
        · exact Or.inl (mem_interior_iff_mem_nhds.2 ((hloc w hw).mono fun _ h' => h'.2 h))
        · exact Or.inr (mem_interior_iff_mem_nhds.2 ((hloc w hw).mono fun _ h' h'' => h (h'.1 h''))))
      ⟨y, hy, mem_interior_iff_mem_nhds.2 ((hloc y hy).mono fun _ h' => h'.2 h4)⟩ ⟨y', hy', mem_interior_iff_mem_nhds.2 ((hloc y' hy').mono fun _ h' h'' => h5 (h'.1 h''))⟩
    have h8 : w ∈ {w | ∃ s ∈ S, (leCausality A).le ⊤ w s} := interior_subset h6
    have h9 : w ∈ {w | ¬ ∃ s ∈ S, (leCausality A).le ⊤ w s} := interior_subset h7
    exact h9 h8
  -- a point of `V ∖ {x}` on the side of `x`
  obtain ⟨y₀, hy₀, hside⟩ : ∃ y ∈ V \ {x}, (∃ s ∈ S, (leCausality A).le ⊤ y s) ↔ ∃ s ∈ S, (leCausality A).le ⊤ x s := by
    have hsub : ∀ {γ : ℝ → M}, A.IsCurve (KLe (-1)) γ → ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b → (leCausality A).le ⊤ (γ a) (γ b) := fun {γ} hγ {a b} ha hb hab =>
      ((causalCurveIn_iff (A := A) (by norm_num)).2 (InextensibleCurves.isCausalCurveOver_Icc_iff.2 hγ)).le_of_le ha hb hab
    have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    by_cases h4 : ∃ s ∈ S, (leCausality A).le ⊤ x s
    · obtain ⟨s, hs, h5⟩ := h4
      obtain ⟨γ, hγ, -, h6, h7⟩ := (le_iff (by norm_num)).1 h5
      obtain ⟨t, ht, h8, h9⟩ := exists_mem_near hγ.1 hVo i0 i1 (h6 ▸ hxV) (h7 ▸ fun h => hVS s h hs)
      exact ⟨γ t, ⟨h8, h6 ▸ h9⟩, iff_of_true ⟨s, hs, h7 ▸ hsub hγ ht i1 ht.2⟩ ⟨s, hs, h5⟩⟩
    · obtain ⟨s, hs, h5⟩ := (before_or_after hV hS x).resolve_left h4
      obtain ⟨γ, hγ, -, h6, h7⟩ := (le_iff (by norm_num)).1 h5
      obtain ⟨t, ht, h8, h9⟩ := exists_mem_near hγ.1 hVo i1 i0 (h7 ▸ hxV) (h6 ▸ fun h => hVS s h hs)
      exact ⟨γ t, ⟨h8, h7 ▸ h9⟩, iff_of_false (fun ⟨s', hs', h10⟩ => hVS _ h8 (mem_of_between hV hS hs hs' (h6 ▸ hsub hγ i0 ht ht.1) h10)) h4⟩
  filter_upwards [hVo.mem_nhds hxV] with y hy
  refine ⟨hVS y hy, ?_⟩
  by_cases h : y = x
  · rw [h]
  · exact ⟨fun h4 => hside.1 (hconst y ⟨hy, h⟩ y₀ hy₀ h4), fun h4 => hconst y₀ hy₀ y ⟨hy, h⟩ (hside.2 h4)⟩

/-- **What is reached from a Cauchy surface is closed**, towards the future and towards the past: `M` a 3-manifold, every interaction isolated and
the other singular points on particles, every causal curve with the clause at the interactions. -/
theorem isClosed_reached (hV : ∀ γ, A.IsCurve (KLe (-1)) γ → A.IsCurveV (KLe (-1)) γ) (hS : IsCauchySurfaceV A S) (hM : IsTopologicalManifold 3 M)
    (hW : ∀ x, ∀ᶠ y in 𝓝[≠] x, ∃ W : Opens M, y ∈ W ∧ (A.restrictOpens W).IsParticleStructure) (b : Bool) : IsClosed (reached b A S) := by
  have hself : ∀ s : M, (leCausality A).le ⊤ s s := fun s => (leCausality A).le_refl trivial
  cases b
  · rw [reached_false hV, ← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    have hxS : x ∉ S := fun h => hx ⟨x, h, hself x⟩
    filter_upwards [side_near hV hS hM hW hxS] with y hy h using hx (hy.2.1 h)
  · rw [reached_true hV, ← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    have hxS : x ∉ S := fun h => hx ⟨x, h, hself x⟩
    have h1 := (before_or_after hV hS x).resolve_right hx
    filter_upwards [side_near hV hS hM hW hxS] with y hy
    rintro ⟨s, hs, h2⟩
    obtain ⟨s', hs', h3⟩ := hy.2.2 h1
    exact hy.1 (mem_of_between hV hS hs hs' h2 h3)

end Closed

/-! ## 7. The data from the paper's hypotheses -/

section Part

variable {M W : Type*} [TopologicalSpace M] [TopologicalSpace W] {A : SingularKStructure (-1) M} {S : Set M} {Q : SingularKStructure (-1) W} {j : W → M}

/-- Every causal curve that is only continuous at the interactions has the clause there. -/
def HasClause (A : SingularKStructure (-1) M) : Prop := ∀ γ, A.IsCurve (KLe (-1)) γ → A.IsCurveV (KLe (-1)) γ

/-- The interactions are isolated, and the other singular points are on particles: every point has a neighbourhood in which every other point has
a neighbourhood with particles only. -/
def HasIsolatedInteractions (A : SingularKStructure (-1) M) : Prop := ∀ x, ∀ᶠ y in 𝓝[≠] x, ∃ O : Opens M, y ∈ O ∧ (A.restrictOpens O).IsParticleStructure

theorem hasClause_of_particles (hA : A.IsParticleStructure) : HasClause A := fun _ hγ => (isCurveV_iff_of_not_interaction fun _ _ => hA.not_isInteraction _).2 hγ

theorem hasIsolatedInteractions_of_one [T1Space M] {p₀ : M} (h : GX.SurgeryExample.IsOneInteractionSpacetime A p₀) : HasIsolatedInteractions A := by
  have hP : (A.restrictOpens ⟨{p₀}ᶜ, isOpen_compl_singleton⟩).IsParticleStructure := by
    intro y hy
    haveI : Nonempty (⟨{p₀}ᶜ, isOpen_compl_singleton⟩ : Opens M) := ⟨y⟩
    obtain ⟨L, tL, C, Δ, ⟨φ, h1, h2, h3⟩, h4⟩ := h.particles y hy y.2
    obtain ⟨ψ, hs, hψ, hI⟩ := A.isIsometricEmbedding_restrictOpens (⟨{p₀}ᶜ, isOpen_compl_singleton⟩ : Opens M)
    have e : ψ y = y := congrFun hψ y
    exact ⟨L, tL, C, Δ, ⟨ψ.trans φ, by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hs ▸ mem_univ y, by show ψ y ∈ φ.source; rw [e]; exact h1⟩,
      by show φ (ψ y) ∈ (Susp.O : Set (Susp (BiSusp L))); rw [e]; exact h2, hI.trans h3⟩, h4⟩
  intro x
  by_cases hx : x = p₀
  · rw [hx]; filter_upwards [self_mem_nhdsWithin] with y hy using ⟨_, hy, hP⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hx)] with y hy using ⟨_, hy, hP⟩

theorem hasClause_part (hj : Q.IsIsometricEmbedding A j) (h : HasClause A) : HasClause Q := fun γ hγ => by
  obtain ⟨g, hg, hg'⟩ := exists_inverse hj
  obtain ⟨ψ, hs, rfl, hψ⟩ := hj
  have h1 := hg' true _ (h _ (hψ.isCurve (isKInvariant_kle _) hγ fun _ _ => hs ▸ mem_univ _)) fun s _ => mem_range_self (γ s)
  exact isCurveV_congr h1 fun s _ => (hg (γ s)).symm

theorem hasIsolatedInteractions_part (hj : Q.IsIsometricEmbedding A j) (h : HasIsolatedInteractions A) : HasIsolatedInteractions Q := by
  intro x
  have h1 : Tendsto j (𝓝[≠] x) (𝓝[≠] (j x)) := tendsto_nhdsWithin_iff.2 ⟨(hj.isOpenEmbedding.continuous.tendsto x).mono_left nhdsWithin_le_nhds, by
    filter_upwards [self_mem_nhdsWithin] with y hy using fun e => hy (hj.injective e)⟩
  filter_upwards [h1.eventually (h (j x))]
  rintro y ⟨O, hyO, hO⟩
  set O' : Opens W := ⟨j ⁻¹' O, O.isOpen.preimage hj.isOpenEmbedding.continuous⟩ with hO'
  haveI : Nonempty O' := ⟨⟨y, hyO⟩⟩
  exact ⟨O', hyO, CauchyPrinted.isParticleStructure_of_isIsometricEmbedding hO ((hj.comp (Q.isIsometricEmbedding_restrictOpens O')).codRestrict O fun w => w.2)⟩

/-- **A Cauchy surface of `M` is one of an open part that contains it and that is a future set, or a past set.** -/
theorem isCauchySurfaceV_part [T1Space M] [SecondCountableTopology M] (hV : HasClause A) (hS : IsCauchySurfaceV A S) (hj : Q.IsIsometricEmbedding A j)
    (hSj : S ⊆ range j) (b : Bool) (hstay : ∀ γ, dir b (A.IsCurveV (KLe (-1))) γ → γ 0 ∈ range j → ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ range j) : IsCauchySurfaceV Q (j ⁻¹' S) := by
  obtain ⟨g, hg, hg'⟩ := exists_inverse hj
  refine ⟨?_, ?_, fun I c hc => ?_⟩
  · obtain ⟨ψ, hs, rfl, hψ⟩ := hj
    have hsub : S ⊆ ψ.symm.source := fun x hx => by
      obtain ⟨w, rfl⟩ := hSj hx; exact ψ.map_source (hs ▸ mem_univ w)
    have e : ψ.symm '' S = ψ ⁻¹' S := by
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩; show ψ (ψ.symm x) ∈ S; rwa [ψ.right_inv (hsub hx)]
      · exact fun hw => ⟨ψ w, hw, ψ.left_inv (hs ▸ mem_univ w)⟩
    have h1 := hψ.symm.isSpacelikeSurface_image hsub hS.1 (e ▸ hS.1.1.preimage (ψ.to_isOpenEmbedding hs).continuous)
    rwa [e] at h1
  · intro γ hγ _ h0 h1 ⟨s, hs, hne⟩
    exact hS.2.1 _ (dir_comp true hj hγ) (fun _ _ => trivial) h0 h1 ⟨s, hs, fun e => hne (hj.injective e)⟩
  · set O : Opens M := ⟨range j, hj.isOpenEmbedding.isOpen_range⟩ with hO
    have hle : ∀ {x y}, (leCausality A).le ⊤ x y → ∃ γ, A.IsCurveV (KLe (-1)) γ ∧ γ 0 = x ∧ γ 1 = y := fun h => by
      obtain ⟨γ, hγ, -, h0, h1⟩ := (le_iff (by norm_num)).1 h; exact ⟨γ, hV γ hγ, h0, h1⟩
    have hconv : (leCausality A).CausallyConvexIn (O : Set M) ⊤ := by
      refine ⟨fun _ _ => trivial, ?_⟩
      rintro x hx z hz y ⟨⟨_, rfl, hyz⟩, ⟨_, rfl, hxy⟩⟩
      cases b
      · obtain ⟨γ, hγ, rfl, rfl⟩ := hle hyz
        have := hstay (fun t => γ (1 - t)) (by show A.IsCurveV _ _; simpa using hγ) (by show γ (1 - 0) ∈ range j; rw [sub_zero]; exact hz) 1 ⟨zero_le_one, le_rfl⟩
        rw [sub_self] at this; exact this
      · obtain ⟨γ, hγ, rfl, rfl⟩ := hle hxy
        exact hstay γ hγ hx 1 ⟨zero_le_one, le_rfl⟩
    have hc1 : (leCausality A).CausalCurveIn ⊤ I (j ∘ c) := (causalCurveIn_iff (by norm_num)).2 ⟨hc.1.1, hc.1.2.1, fun a ha b' hb hab => IsCurveV.isCurve (dir_comp true hj (hc.1.2.2 a ha b' hb hab))⟩
    have hin : (leCausality A).Inextensible O I (j ∘ c) := by
      refine ⟨⟨hc1.nonempty, hc1.ordConnected, fun a ha b' hb => (hc1.curve a ha b' hb).restrict le_rfl le_rfl le_top fun t _ => mem_range_self _⟩, ?_⟩
      rintro ⟨I', c', k1, ⟨φ, p1, p2, p3, p4⟩, t', ht', k3⟩
      have hr : ∀ t ∈ I', c' t ∈ range j := fun t ht => k1.mem ht
      have k1' := (causalCurveIn_iff (A := A) (by norm_num)).1 ⟨k1.nonempty, k1.ordConnected, fun a ha b' hb => (k1.curve a ha b' hb).mono_opens (leCausality A).isRelFamily_le le_top⟩
      refine hc.2 ⟨I', g ∘ c', ⟨k1'.1, k1'.2.1, fun a ha b' hb hab => hg' true _ (hV _ (k1'.2.2 a ha b' hb hab)) fun s hs =>
        hr _ (k1'.2.1.out ha hb ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩)⟩, ⟨φ, p1, p2, p3, fun t ht => by show g (c' (φ t)) = c t; rw [p4 t ht]; exact hg _⟩, t', ht', fun t ht e => k3 t ht ?_⟩
      obtain ⟨w, hw⟩ := hr t' ht'
      have e' : g (c' t') = c t := e
      rw [← hw, hg] at e'
      rw [← hw, e']; rfl
    obtain ⟨_, ⟨t, ht, rfl⟩, h2⟩ := isCauchySurfaceOn_of_convex (isCauchySurface_leCausality hV hS) hconv hSj hin
    exact ⟨c t, mem_image_of_mem c ht, h2⟩

/-- **The data, from what the text gives**: `M` is a Hausdorff, second countable 3-manifold with isolated interactions between particles, every causal curve
of `M` has the clause at the interactions, `S` is a Cauchy surface; the common part is a future set (a past set) that contains `S`. That it has `S` as a Cauchy
surface, and that what is reached from `S` is closed, follow. -/
theorem IsExtensionData.of {N : Type*} [TopologicalSpace N] [T2Space M] [SecondCountableTopology M] {b : Bool} (hM : IsTopologicalManifold 3 M) (hI : HasIsolatedInteractions A)
    (hV : HasClause A) (hS : IsCauchySurfaceV A S) (hne : S.Nonempty) (hj : Q.IsIsometricEmbedding A j) (hSj : S ⊆ range j)
    (hstay : ∀ γ, dir b (A.IsCurveV (KLe (-1))) γ → γ 0 ∈ range j → ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ range j) {C : Causal.Causality W} (hC : C.toPrecausality = Q.precausality)
    {B : SingularKStructure (-1) N} {D : Causal.Causality N} {f : W → N} (hB : B.IsParticleStructure) (hf : Q.IsIsometricEmbedding B f)
    (hT : B.IsCauchySurfaceFor D (f '' (j ⁻¹' S))) : IsExtensionData b A S Q j C B D f where
  cauchy := hS
  nonempty := hne
  part := hj
  subset := hSj
  stay := hstay
  closed := isClosed_reached hV hS hM hI b
  particles := hB
  embedding := ⟨hf, (isCauchySurfaceV_iff (by norm_num) (CauchyPrinted.isParticleStructure_of_isIsometricEmbedding hB hf).not_isInteraction hC).1
    (isCauchySurfaceV_part hV hS hj hSj b hstay), hT⟩

end Part

/-! ## 8. The extended spacetime -/

section Main

universe u v w

variable {M : Type u} {N : Type v} {W : Type w} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace W] [T2Space M] [T2Space N] [SecondCountableTopology N]
  {b : Bool} {A : SingularKStructure (-1) M} {S : Set M} {Q : SingularKStructure (-1) W} {j : W → M} {C : Causal.Causality W} {B : SingularKStructure (-1) N}
  {D : Causal.Causality N} {f : W → N}

/-- **What `X` is, for `M`**: a Hausdorff singular AdS spacetime (if `M` is one) that contains `M` and the part of `N` that is `f(U)` or after (before) `f(S)`, by
isometric embeddings that agree on `U` and nowhere else; its interactions are those of `M`; and `S` is a Cauchy surface of it. -/
structure IsExtension (h : IsExtensionData b A S Q j C B D f) {X : Type*} [TopologicalSpace X] (𝒳 : SingularKStructure (-1) X) (i : M → X) (k : h.ahead → X) : Prop where
  t2 : T2Space X
  emb₁ : A.IsIsometricEmbedding 𝒳 i
  emb₂ : (B.restrictOpens h.ahead).IsIsometricEmbedding 𝒳 k
  cover : range i ∪ range k = univ
  glue : ∀ x y, i x = k y ↔ ∃ w, j w = x ∧ f w = (y : N)
  interactions : ∀ z, 𝒳.IsInteraction z ↔ ∃ x, A.IsInteraction x ∧ i x = z
  cauchy : IsCauchySurfaceV 𝒳 (i '' S)
  spacetime : IsSingularAdSSpacetime M A → IsSingularAdSSpacetime X 𝒳
  countable : SecondCountableTopology M → SecondCountableTopology X

/-- **The extension of a spacetime with interactions after (before) the Cauchy surface `S`** (l.2775–2777). -/
theorem IsExtensionData.isExtension (h : IsExtensionData b A S Q j C B D f) : IsExtension h h.str h.fromM h.fromN where
  t2 := h.t2Space
  emb₁ := h.emb₁
  emb₂ := h.emb₂
  cover := h.cover
  glue x y := h.eq_iff.trans (exists_congr fun _ => and_congr_right fun _ => Subtype.ext_iff)
  interactions := h.isInteraction_iff
  cauchy := h.isCauchySurfaceV_image h.cauchy fun _ hx _ => hx
  spacetime hM := by
    haveI := h.t2Space
    exact GX.SurgeryExample.isSingularKSpacetime_glue _ _ h.t2Space hM h.particles.restrictOpens.isSingularAdSSpacetime
  countable hM := secondCountableTopology_gluing h.part.isOpenEmbedding h.isIsometricEmbedding_toAhead.isOpenEmbedding

end Main

/-! ## 9. The two sides -/

namespace IsExtensionData

/-- Two causal curves, end to end at a point which is not an interaction. -/
theorem dir_join {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} (b : Bool) {γ₁ γ₂ : ℝ → M} (h₁ : dir b (A.IsCurveV (KLe (-1))) γ₁)
    (h₂ : dir b (A.IsCurveV (KLe (-1))) γ₂) (hj : γ₁ 1 = γ₂ 0) (hn : ¬ A.IsInteraction (γ₁ 1)) : dir b (A.IsCurveV (KLe (-1))) (concatPath γ₁ γ₂) := by
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  refine dir_of_curveOver b (I := Icc 0 1) (curveOver_concat (by norm_num) b hhalf (by rwa [concatPath_half]) ordConnected_Icc ?_ ?_) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  · refine ⟨⟨1 / 2, hhalf, show (1 / 2 : ℝ) ≤ 1 / 2 from le_rfl⟩, ordConnected_Icc.inter ordConnected_Iic, fun x hx y hy hxy => ?_⟩
    have hy2 : y ≤ 1 / 2 := hy.2
    refine dir_congr b ((curveOver_dir b h₁).2.2 (2 * x) ⟨by linarith [hx.1.1], by linarith⟩ (2 * y) ⟨by linarith [hy.1.1], by linarith⟩ (by linarith)) fun s hs => ?_
    rw [concatPath_of_le (by nlinarith [hs.2])]; congr 1; ring
  · refine ⟨⟨1 / 2, hhalf, show (1 / 2 : ℝ) ≤ 1 / 2 from le_rfl⟩, ordConnected_Icc.inter ordConnected_Ici, fun x hx y hy hxy => ?_⟩
    have hx2 : 1 / 2 ≤ x := hx.2
    refine dir_congr b ((curveOver_dir b h₂).2.2 (2 * x - 1) ⟨by linarith, by linarith [hx.1.2]⟩ (2 * y - 1) ⟨by linarith, by linarith [hy.1.2]⟩ (by linarith)) fun s hs => ?_
    rw [concatPath_of_ge hj (by nlinarith [hs.1])]; congr 1; ring

theorem dir_not {M : Type*} {Γ : (ℝ → M) → Prop} (b : Bool) {γ : ℝ → M} : dir (!b) Γ γ ↔ dir b Γ fun t => γ (1 - t) := by
  cases b
  · show Γ γ ↔ Γ _
    simp only [sub_sub_cancel]
  · exact Iff.rfl

theorem isAchronalFor_dir {M : Type*} {Γ : (ℝ → M) → Prop} {S : Set M} (b : Bool) (h : IsAchronalFor Γ univ S) : IsAchronalFor (dir b Γ) univ S := by
  cases b
  · rintro γ hγ - k0 k1 ⟨s, hs, hne⟩
    have key : ∀ t ∈ Icc (0 : ℝ) 1, γ t = γ 1 := fun t ht => by
      by_contra e
      refine h _ hγ (fun _ _ => trivial) (by simpa using k1) (by simpa using k0) ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      show γ (1 - (1 - t)) ≠ γ (1 - 0)
      rwa [sub_sub_cancel, sub_zero]
    exact hne ((key s hs).trans (key 0 ⟨le_rfl, zero_le_one⟩).symm)
  · exact h

universe u v w v' w'

variable {M : Type u} {N : Type v} {W : Type w} {N' : Type v'} {W' : Type w'} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace W] [TopologicalSpace N']
  [TopologicalSpace W'] [T2Space N] [SecondCountableTopology N]
  {b : Bool} {A : SingularKStructure (-1) M} {S S' : Set M} {Q : SingularKStructure (-1) W} {j : W → M} {C : Causal.Causality W} {B : SingularKStructure (-1) N}
  {D : Causal.Causality N} {f : W → N} {Q' : SingularKStructure (-1) W'} {j' : W' → M} {C' : Causal.Causality W'} {B' : SingularKStructure (-1) N'}
  {D' : Causal.Causality N'} {f' : W' → N'}

omit [T2Space N] [SecondCountableTopology N] in
/-- The common part has no interaction. -/
theorem noInteraction (h : IsExtensionData b A S Q j C B D f) {x : M} (hx : x ∈ range j) : ¬ A.IsInteraction x := by
  obtain ⟨w, rfl⟩ := hx
  exact fun h1 => (CauchyPrinted.isParticleStructure_of_isIsometricEmbedding h.particles h.embedding.1).not_isInteraction w ((isInteraction_iff_of_embedding h.part w).2 h1)

omit [T2Space N] [SecondCountableTopology N] in
/-- A point which is not an interaction, reached from `S` and from which `S` is reached, is on `S`. -/
theorem mem_of_both (hS : IsCauchySurfaceV A S) (c : Bool) {x : M} (hx : ¬ A.IsInteraction x) (h1 : x ∈ reached c A S) (h2 : x ∈ reached (!c) A S) : x ∈ S := by
  obtain ⟨γ₁, hγ₁, h10, h11⟩ := h1
  obtain ⟨γ₂, hγ₂, h20, h21⟩ := h2
  have h3 := dir_join c hγ₁ ((dir_not c).1 hγ₂) (by rw [h11, sub_zero, h21]) (h11 ▸ hx)
  have e0 : concatPath γ₁ (fun t => γ₂ (1 - t)) 0 = γ₁ 0 := concatPath_zero _ _
  have e1 : concatPath γ₁ (fun t => γ₂ (1 - t)) 1 = γ₂ 0 := by rw [concatPath_one]; simp
  have e2 : concatPath γ₁ (fun t => γ₂ (1 - t)) (1 / 2) = x := by rw [concatPath_half, h11]
  by_contra hn
  have hne : ∀ s ∈ S, x ≠ s := fun s hs e => hn (e ▸ hs)
  refine isAchronalFor_dir c hS.2.1 _ h3 (fun _ _ => trivial) (by rw [e0]; exact h10) (by rw [e1]; exact h20) ⟨1 / 2, by norm_num, ?_⟩
  rw [e2, e0]
  exact hne _ h10

/-- A causal curve of `X` that starts in `M` and goes away from the added part stays in `M`. -/
theorem mem_of_start (h : IsExtensionData b A S Q j C B D f) {γ : ℝ → h.Space} (hγ : dir (!b) (h.str.IsCurveV (KLe (-1))) γ) (h0 : γ 0 ∈ range h.fromM) :
    ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ range h.fromM := by
  intro s hs
  have h1 := (dir_not b).1 hγ
  have := mem_of_later (fun _ => dir_continuousOn b) h.emb₁.isOpenEmbedding.isOpen_range h.emb₂.isOpenEmbedding.isOpen_range h.cover h.first_of_later
      (curveOver_dir b h1) (s := 1 - s) (t := 1) ⟨by linarith [hs.2], by linarith [hs.1]⟩ ⟨zero_le_one, le_rfl⟩ (by linarith [hs.1]) (by simpa using h0)
  simpa using this

/-- What is reached in `X`, away from the added part, from a set of `M`. -/
theorem reached_away (h : IsExtensionData b A S Q j C B D f) (S' : Set M) : reached (!b) h.str (h.fromM '' S') = h.fromM '' reached (!b) A S' := by
  ext z
  constructor
  · rintro ⟨γ, hγ, ⟨s, hs, h0⟩, rfl⟩
    have hm := h.mem_of_start hγ (h0 ▸ mem_range_self s)
    obtain ⟨g, hg, hg'⟩ := exists_inverse h.emb₁
    obtain ⟨x, hx⟩ := hm 1 ⟨zero_le_one, le_rfl⟩
    refine ⟨x, ⟨g ∘ γ, hg' _ γ hγ hm, ?_, ?_⟩, hx⟩
    · show g (γ 0) ∈ S'; rw [← h0, hg]; exact hs
    · show g (γ 1) = x; rw [← hx, hg]
  · rintro ⟨_, ⟨γ, hγ, h0, rfl⟩, rfl⟩
    exact ⟨_, dir_comp _ h.emb₁ hγ, ⟨_, h0, rfl⟩, rfl⟩

omit [T2Space N] [SecondCountableTopology N] in
/-- A Cauchy surface `S'` before `S` has no point after `S`, except on `S`. -/
theorem mem_of_before (h : IsExtensionData b A S Q j C B D f) (hb : S' ⊆ reached (!b) A S) {x : M} (hx : x ∈ S') (h1 : x ∈ reached b A S) : x ∈ S := by
  exact mem_of_both h.cauchy b (h.noInteraction (by obtain ⟨γ, hγ, h0, rfl⟩ := h1; exact h.stay γ hγ (h.subset h0) 1 ⟨zero_le_one, le_rfl⟩)) h1 (hb hx)

/-- **The data for the other side are kept**: if `S'` is before `S`, the extension after `S` still has the data of an extension before `S'`. -/
theorem other [T2Space M] (h : IsExtensionData b A S Q j C B D f) (h' : IsExtensionData (!b) A S' Q' j' C' B' D' f') (hb : S' ⊆ reached (!b) A S) :
    IsExtensionData (!b) h.str (h.fromM '' S') Q' (h.fromM ∘ j') C' B' D' f' where
  cauchy := h.isCauchySurfaceV_image h'.cauchy fun _ hx h1 => h.mem_of_before hb hx h1
  nonempty := h'.nonempty.image _
  part := h.emb₁.comp h'.part
  subset := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, rfl⟩ := h'.subset hx
    exact ⟨w, rfl⟩
  stay := by
    rintro γ hγ ⟨w, hw⟩ s hs
    have hm := h.mem_of_start hγ (hw ▸ mem_range_self (j' w))
    obtain ⟨g, hg, hg'⟩ := exists_inverse h.emb₁
    have e : g (γ 0) = j' w := by rw [← hw]; exact hg _
    obtain ⟨w', hw'⟩ := h'.stay _ (hg' _ γ hγ hm) (show g (γ 0) ∈ range j' from e ▸ mem_range_self w) s hs
    obtain ⟨x, hx⟩ := hm s hs
    refine ⟨w', ?_⟩
    have e' : j' w' = g (γ s) := hw'
    show h.fromM (j' w') = γ s
    rw [e', ← hx, hg]
  closed := by
    rw [h.reached_away]
    refine h.isClosed_image h'.closed fun x hx h1 => ?_
    have hxn := h.noInteraction (h.mem_of_reached h1)
    refine mem_of_both h.cauchy b hxn h1 ?_
    -- `x ≤ s' ≤ s`
    obtain ⟨γ₁, hγ₁, h10, h11⟩ := hx
    obtain ⟨γ₂, hγ₂, h20, h21⟩ := hb h10
    refine ⟨_, dir_join (!b) hγ₂ hγ₁ h21 (h21 ▸ h'.noInteraction (h'.subset h10)), ?_, ?_⟩
    · rw [concatPath_zero]; exact h20
    · rw [concatPath_one, h11]
  particles := h'.particles
  embedding := by
    have e : h.fromM ∘ j' ⁻¹' (h.fromM '' S') = j' ⁻¹' S' := by
      rw [preimage_comp, preimage_image_eq _ h.emb₁.injective]
    rw [e]; exact h'.embedding

/-- **The two sides at once** (l.2775–2777): `S'` is a Cauchy surface before `S`. The extension before `S'` of the extension after `S` is a Hausdorff singular
AdS spacetime that contains `M` and the two added parts, its interactions are those of `M`, and `S`, `S'` are Cauchy surfaces of it. -/
theorem isExtension_both [T2Space M] [T2Space N'] [SecondCountableTopology N'] (h : IsExtensionData b A S Q j C B D f) (h' : IsExtensionData (!b) A S' Q' j' C' B' D' f')
    (hb : S' ⊆ reached (!b) A S) : IsExtension (h.other h' hb) (h.other h' hb).str (h.other h' hb).fromM (h.other h' hb).fromN ∧
      IsCauchySurfaceV (h.other h' hb).str (((h.other h' hb).fromM ∘ h.fromM) '' S) ∧
      ∀ z, (h.other h' hb).str.IsInteraction z ↔ ∃ x, A.IsInteraction x ∧ (h.other h' hb).fromM (h.fromM x) = z := by
  haveI := h.t2Space
  refine ⟨(h.other h' hb).isExtension, ?_, fun z => ?_⟩
  · rw [image_comp]
    refine (h.other h' hb).isCauchySurfaceV_image (h.isCauchySurfaceV_image h.cauchy fun _ hx _ => hx) ?_
    rintro _ ⟨x, hx, rfl⟩ h1
    rw [h.reached_away] at h1
    obtain ⟨x', hx', e⟩ := h1
    obtain rfl := h.emb₁.injective e
    refine mem_image_of_mem _ ?_
    -- `x ≤ s' ≤ s`, `x` and `s` on `S`
    obtain ⟨γ₁, hγ₁, h10, h11⟩ := hx'
    have h2 := h.mem_of_before hb h10 ⟨_, (dir_not b).1 hγ₁, by rw [sub_zero, h11]; exact hx, by rw [sub_self]⟩
    by_contra hn
    refine isAchronalFor_dir (!b) h.cauchy.2.1 γ₁ hγ₁ (fun _ _ => trivial) h2 (h11 ▸ hx) ⟨1, ⟨zero_le_one, le_rfl⟩, fun e => hn ?_⟩
    rw [← h11, e]; exact h10
  · rw [(h.other h' hb).isInteraction_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := (h.isInteraction_iff y).1 hy
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, (h.isInteraction_iff _).2 ⟨x, hx, rfl⟩, rfl⟩

end IsExtensionData

/-! ## 10. With the maximal extensions of the parts without interaction -/

section Maximal

universe u

variable {M : Type u} [TopologicalSpace M] {A : SingularKStructure (-1) M} {S : Set M}

/-- **The maximal extension after (before) all the interactions** (l.2775–2777). `U` is an open part of `M`, with particles only, that contains `S` and that no
causal curve towards the future (the past) leaves; `S` is compact. `(U, S)` has a maximal extension `N`, and with it the data of an extension of `M`. -/
theorem exists_data_maximal [T2Space M] [SecondCountableTopology M] (b : Bool) (hM : IsTopologicalManifold 3 M) (hI : HasIsolatedInteractions A) (hV : HasClause A)
    (hS : IsCauchySurfaceV A S) (hne : S.Nonempty) (hK : IsCompact S) {U : Opens M} (hSU : S ⊆ U) (hU : (A.restrictOpens U).IsParticleStructure)
    (hstay : ∀ γ, dir b (A.IsCurveV (KLe (-1))) γ → γ 0 ∈ U → ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T2Space N) (_ : SecondCountableTopology N) (B : SingularKStructure (-1) N) (D : Causal.Causality N) (f : U → N),
      IsExtensionData b A S (A.restrictOpens U) Subtype.val ((A.restrictOpens U).adsParticleCausality hU) B D f ∧ B.IsMaximalCauchy D (f '' (Subtype.val ⁻¹' S)) := by
  haveI : Nonempty U := let ⟨s, hs⟩ := hne; ⟨⟨s, hSU hs⟩⟩
  have hj := A.isIsometricEmbedding_restrictOpens U
  have hr : range (Subtype.val : U → M) = U := Subtype.range_coe
  have hstay' : ∀ γ, dir b (A.IsCurveV (KLe (-1))) γ → γ 0 ∈ range (Subtype.val : U → M) → ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ range (Subtype.val : U → M) := by rwa [hr]
  have hC := (A.restrictOpens U).adsParticleCausality_toPrecausality hU
  have hSC := (isCauchySurfaceV_iff (by norm_num) hU.not_isInteraction hC).1 (isCauchySurfaceV_part hV hS hj (hr.symm ▸ hSU) b hstay')
  have hK' : IsCompact (Subtype.val ⁻¹' S : Set U) := hj.isOpenEmbedding.isInducing.isCompact_preimage_iff (hr.symm ▸ hSU) |>.2 hK
  obtain ⟨N, _, B, D, f, ⟨h1, h2, h3, -⟩, -, h4, h5, -⟩ := exists_maximal_extension_unique hU.isSingularAdSSpacetime hU hSC hK'
  exact ⟨N, _, h1.1.t2Space, h3, B, D, f, .of hM hI hV hS hne hj (hr.symm ▸ hSU) hstay' hC h2 h4.1 h4.2.2, h5⟩

/-- **The extension of a spacetime with interactions of l.2773–2779**: « the maximal extension in the future of a Cauchy surface in the future of all interactions,
and the maximal extension in the past of a Cauchy surface contained in the past of all interactions ». `S₁` and `S₂` are compact Cauchy surfaces of `M`, `S₁` before
`S₂`; `U₂` is a future set with particles only that contains `S₂`, `U₁` a past set with particles only that contains `S₁`. Two hypotheses are not in the text: the interactions are
isolated and between particles, and every causal curve has the clause of record at them (`HasClause`). `(U₂, S₂)` and `(U₁, S₁)` have maximal
extensions `N₂` and `N₁`, and there is a Hausdorff singular AdS spacetime `X` that is the union of `M`, of `N₂⁺ = f₂(U₂) ∪ I⁺(f₂(S₂))` and of
`N₁⁻ = f₁(U₁) ∪ I⁻(f₁(S₁))`, isometrically embedded. `S₁` and `S₂` are Cauchy surfaces of `X`, and `X` has no other interaction than those of `M`. -/
theorem exists_extension_both [SecondCountableTopology M] (hM : IsSingularAdSSpacetime M A) (hI : HasIsolatedInteractions A) (hV : HasClause A) {S₁ S₂ : Set M}
    (hS₁ : IsCauchySurfaceV A S₁) (hS₂ : IsCauchySurfaceV A S₂) (hne₁ : S₁.Nonempty) (hne₂ : S₂.Nonempty) (hK₁ : IsCompact S₁) (hK₂ : IsCompact S₂)
    (hb : ∀ x ∈ S₁, ∃ γ, A.IsCurveV (KLe (-1)) γ ∧ γ 0 = x ∧ γ 1 ∈ S₂) {U₁ U₂ : Opens M} (hSU₁ : S₁ ⊆ U₁) (hSU₂ : S₂ ⊆ U₂)
    (hU₁ : (A.restrictOpens U₁).IsParticleStructure) (hU₂ : (A.restrictOpens U₂).IsParticleStructure)
    (hpast : ∀ γ, A.IsCurveV (KLe (-1)) γ → γ 1 ∈ U₁ → ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U₁) (hfut : ∀ γ, A.IsCurveV (KLe (-1)) γ → γ 0 ∈ U₂ → ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U₂) :
    ∃ (N₁ N₂ : Type u) (_ : TopologicalSpace N₁) (_ : TopologicalSpace N₂) (B₁ : SingularKStructure (-1) N₁) (B₂ : SingularKStructure (-1) N₂)
      (D₁ : Causal.Causality N₁) (D₂ : Causal.Causality N₂) (f₁ : U₁ → N₁) (f₂ : U₂ → N₂) (O₁ : Opens N₁) (O₂ : Opens N₂)
      (X : Type u) (_ : TopologicalSpace X) (𝒳 : SingularKStructure (-1) X) (i : M → X) (k₁ : O₁ → X) (k₂ : O₂ → X),
      ((A.restrictOpens U₁).IsCauchyEmbeddingFor B₁ ((A.restrictOpens U₁).adsParticleCausality hU₁) D₁ f₁ (Subtype.val ⁻¹' S₁) ∧ B₁.IsMaximalCauchy D₁ (f₁ '' (Subtype.val ⁻¹' S₁)) ∧
        (O₁ : Set N₁) = range f₁ ∪ D₁.Iminus ⊤ (f₁ '' (Subtype.val ⁻¹' S₁))) ∧
      ((A.restrictOpens U₂).IsCauchyEmbeddingFor B₂ ((A.restrictOpens U₂).adsParticleCausality hU₂) D₂ f₂ (Subtype.val ⁻¹' S₂) ∧ B₂.IsMaximalCauchy D₂ (f₂ '' (Subtype.val ⁻¹' S₂)) ∧
        (O₂ : Set N₂) = range f₂ ∪ D₂.Iplus ⊤ (f₂ '' (Subtype.val ⁻¹' S₂))) ∧
      T2Space X ∧ SecondCountableTopology X ∧ IsSingularAdSSpacetime X 𝒳 ∧ A.IsIsometricEmbedding 𝒳 i ∧
      (B₁.restrictOpens O₁).IsIsometricEmbedding 𝒳 k₁ ∧ (B₂.restrictOpens O₂).IsIsometricEmbedding 𝒳 k₂ ∧
      (∀ (w : U₁) (y : O₁), f₁ w = y → k₁ y = i w) ∧ (∀ (w : U₂) (y : O₂), f₂ w = y → k₂ y = i w) ∧ range k₁ ∪ range i ∪ range k₂ = univ ∧
      IsCauchySurfaceV 𝒳 (i '' S₁) ∧ IsCauchySurfaceV 𝒳 (i '' S₂) ∧ ∀ z, 𝒳.IsInteraction z ↔ ∃ x, A.IsInteraction x ∧ i x = z := by
  haveI := hM.1.t2Space
  obtain ⟨N₂, t₂, _, _, B₂, D₂, f₂, h, m₂⟩ := exists_data_maximal true hM.1 hI hV hS₂ hne₂ hK₂ hSU₂ hU₂ hfut
  obtain ⟨N₁, t₁, _, _, B₁, D₁, f₁, h', m₁⟩ := exists_data_maximal false hM.1 hI hV hS₁ hne₁ hK₁ hSU₁ hU₁ fun γ hγ h0 s hs => by
    have := hpast _ hγ (by rw [sub_self]; exact h0) (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rwa [sub_sub_cancel] at this
  have hb' : S₁ ⊆ reached (!true) A S₂ := fun x hx => by
    obtain ⟨γ, hγ, h0, h1⟩ := hb x hx
    refine ⟨fun t => γ (1 - t), ?_, by simpa using h1, by simpa using h0⟩
    show A.IsCurveV _ _
    simp only [sub_sub_cancel]; exact hγ
  have h'' := h.other h' hb'
  obtain ⟨e1, e2, e3⟩ := h.isExtension_both h' hb'
  haveI := h.t2Space
  have hX := h.isExtension.spacetime hM
  haveI := h.isExtension.countable inferInstance
  refine ⟨N₁, N₂, t₁, t₂, B₁, B₂, D₁, D₂, f₁, f₂, h''.ahead, h.ahead, h''.Space, inferInstance, h''.str, h''.fromM ∘ h.fromM, h''.fromN, h''.fromM ∘ h.fromN,
    ⟨h'.embedding, m₁, ?_⟩, ⟨h.embedding, m₂, rfl⟩, e1.t2, e1.countable inferInstance, e1.spacetime hX, h''.emb₁.comp h.emb₁, h''.emb₂, h''.emb₁.comp h.emb₂, ?_, ?_, ?_, ?_, e2, e3⟩
  · have e : h.fromM ∘ (Subtype.val : U₁ → M) ⁻¹' (h.fromM '' S₁) = Subtype.val ⁻¹' S₁ := by rw [preimage_comp, preimage_image_eq _ h.emb₁.injective]
    show range f₁ ∪ D₁.Iminus ⊤ (f₁ '' _) = _
    rw [e]
  · intro w y hw
    exact ((e1.glue _ _).2 ⟨w, rfl, hw⟩).symm
  · intro w y hw
    exact congrArg h''.fromM ((h.isExtension.glue _ _).2 ⟨w, rfl, hw⟩).symm
  · refine eq_univ_of_forall fun z => ?_
    rcases h''.cover.ge (mem_univ z) with ⟨y, rfl⟩ | hz
    · rcases h.cover.ge (mem_univ y) with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact Or.inl (Or.inr ⟨x, rfl⟩)
      · exact Or.inr ⟨x, rfl⟩
    · exact Or.inl (Or.inl hz)
  · rw [image_comp]; exact e1.cauchy

/-- All the hypotheses of `exists_extension_both` hold at once in `ℝ × Q`, `Q` a hyperbolic sphere with three cone points of angle `π/2`, with `S₁ = S₂` and `U₁ = U₂ = M`. There
is no interaction in it. -/
theorem instance_both_hypotheses :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : SecondCountableTopology M) (A : SingularKStructure (-1) M) (S : Set M), IsSingularAdSSpacetime M A ∧ HasIsolatedInteractions A ∧
      HasClause A ∧ IsCauchySurfaceV A S ∧ S.Nonempty ∧ IsCompact S ∧ (∀ x ∈ S, ∃ γ, A.IsCurveV (KLe (-1)) γ ∧ γ 0 = x ∧ γ 1 ∈ S) ∧ S ⊆ (⊤ : Opens M) ∧
      (A.restrictOpens ⊤).IsParticleStructure := by
  obtain ⟨Q, _, A₁, C, S₀, h1, h2, h3, h4, ⟨p, -⟩, h6, h7, -⟩ := GX.SmoothTimeFunction.exists_smoothTimeFunction_instance_compact
  haveI := h1; haveI := h2
  have hV := hasClause_of_particles h4
  have hS := (isCauchySurfaceV_iff (by norm_num) h4.not_isInteraction h6.1).2 h6
  have hne : S₀.Nonempty := by
    rcases before_or_after hV hS p with ⟨s, hs, -⟩ | ⟨s, hs, -⟩ <;> exact ⟨s, hs⟩
  exact ⟨ℝ × Q, _, h2, A₁, S₀, h4.isSingularAdSSpacetime, fun x => Eventually.of_forall fun y => ⟨⊤, trivial, h4.restrictOpens⟩, hV, hS, hne, h7,
    fun x hx => ⟨fun _ => x, hV _ (A₁.isCurve_const x), rfl, hx⟩, fun _ _ => trivial, h4.restrictOpens⟩

end Maximal

/-! ## 11. An instance with an interaction, where the extension is larger than `M` -/

section Instance

open GX.HSTri GX.HSTri.SideTriangle GX.SphHemiCone GX.SurgeryKey GX.AdSCover GX.SurgeryExample GX.SurgerySlice
open GX.CylindricalRetract GX.CauchySmoothing GX.CollisionGlue

universe u

/-- The first clauses of `GX.CollisionCauchy.exists_two_extensions`, with what its statement does not say: the common part `N₀` is a future set of `M₁` and of `M₂`. -/
theorem exists_collision_future {M₁ : Type u} [TopologicalSpace M₁] [T2Space M₁] [SecondCountableTopology M₁] {A₁ : SingularKStructure (-1) M₁} {C : Causal.Causality M₁}
    (hA : A₁.IsParticleStructure) (hG : A₁.IsGloballyHyperbolicFor C) {p : M₁} {L : Type} [TopologicalSpace L] {Γ : GammaLinkCircle L} {Δ : Γ.DevData}
    (hv : A₁.IsSingLinePointVia p Δ) (hQ : Causal.Flat.minkQ (Γ.pt : Causal.Minkowski 2) < 0) (hθ : Γ.coneAngle < 2 * Real.pi) :
    ∃ (S : Set M₁) (N₀ : Opens M₁) (M₂ : Type u) (_ : TopologicalSpace M₂) (A₂ : SingularKStructure (-1) M₂) (e : N₀ → M₂) (p₀ : M₂),
      A₁.IsCauchySurfaceFor C S ∧ S.Nonempty ∧ S ⊆ N₀ ∧ (∀ x ∈ N₀, ∀ y, C.le ⊤ x y → y ∈ N₀) ∧ T2Space M₂ ∧ SecondCountableTopology M₂ ∧
      GX.SurgeryExample.IsOneInteractionSpacetime A₂ p₀ ∧ p₀ ∉ range e ∧ (A₁.restrictOpens N₀).IsIsometricEmbedding A₂ e ∧ HasClause A₂ ∧
      IsCauchySurfaceV A₂ (e '' (Subtype.val ⁻¹' S)) ∧ ∀ γ, A₂.IsCurve (KLe (-1)) γ → γ 0 ∈ range e → (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ range e) := by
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
  have hsec := hchart.isCauchySurfaceV h hB hB' hτ hS
  rw [himg] at hsec
  have hp₀ : p₀ ∉ range (i ∘ opensIncl hNU) := fun h1 => by
    have hO : (Susp.mk (HSTri.vertex 0, 0) : Susp Dbl) ∈ (Susp.O : Set (Susp Dbl)) := rfl
    have h2 : p₀ ∈ (range (i ∘ opensIncl hNU))ᶜ := by
      rw [hrange]
      refine ⟨_, ⟨hchart.sourceK ▸ hchart.vertex_mem h hO, ?_⟩, hchart.vertex _ hO⟩
      rw [h.vertex _ hO, tm_zero, rd_zero, neg_zero]
    exact h2 h1
  have hne : (τ ⁻¹' {(1 : ℝ)}).Nonempty := by
    obtain ⟨γ, -, hγτ, -⟩ := hτ.exists_curve (Causal.Causality.CausalCurveOn.causalCurveIn_Icc
      (Causal.Causality.causalCurveOn_const (a := 0) (b := 0) (show p ∈ (⊤ : Opens M₁) from trivial)) le_rfl)
    exact ⟨γ 1, hγτ 1⟩
  exact ⟨τ ⁻¹' {1}, N₀, M₂, _, A₂, i ∘ opensIncl hNU, p₀, hS, hne, c12, hfut, d1, d2, H.spacetime, hp₀, D.emb₂, fun _ hγ => (hchart.isCurveV_iff h hB hB').2 hγ, hsec,
    fun γ hγ h1 => by rw [← E2] at h1 ⊢; exact hchart.stay h hγ h1⟩

/-- **The instance, for every spacetime with particles.** `M₁` is globally hyperbolic with particles only, `p` a point of a particle of angle less than `2π`. `M` is the spacetime
`M₂` with the interaction `p₀` in the place of the past cone of `p`, without the causal future of one point after `S`. It has all the hypotheses of `IsExtensionData.of` and of
`exists_data_maximal`, `S` compact apart, and `S` is compact if `M₁` has a compact Cauchy surface. `U` embeds in `M₁`, and the extension with `N = M₁` has a point that is not in `M`. -/
theorem exists_extension_of_collision {M₁ : Type u} [TopologicalSpace M₁] [T2Space M₁] [SecondCountableTopology M₁] {A₁ : SingularKStructure (-1) M₁} {C : Causal.Causality M₁}
    (hA : A₁.IsParticleStructure) (hG : A₁.IsGloballyHyperbolicFor C) {p : M₁} {L : Type} [TopologicalSpace L] {Γ : GammaLinkCircle L} {Δ : Γ.DevData}
    (hv : A₁.IsSingLinePointVia p Δ) (hQ : Causal.Flat.minkQ (Γ.pt : Causal.Minkowski 2) < 0) (hθ : Γ.coneAngle < 2 * Real.pi) :
    ∃ (M : Type u) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M) (A : SingularKStructure (-1) M) (p₀ : M) (S : Set M) (U : Opens M)
      (hU : (A.restrictOpens U).IsParticleStructure) (f : U → M₁),
      GX.SurgeryExample.IsOneInteractionSpacetime A p₀ ∧ HasIsolatedInteractions A ∧ HasClause A ∧ IsCauchySurfaceV A S ∧ S.Nonempty ∧ S ⊆ U ∧
      (∀ γ, A.IsCurveV (KLe (-1)) γ → γ 0 ∈ U → ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U) ∧ ((∃ S₀, A₁.IsCauchySurfaceFor C S₀ ∧ IsCompact S₀) → IsCompact S) ∧
      ∃ h : IsExtensionData true A S (A.restrictOpens U) Subtype.val ((A.restrictOpens U).adsParticleCausality hU) A₁ C f, IsExtension h h.str h.fromM h.fromN ∧ ∃ z, z ∉ range h.fromM := by
  obtain ⟨S₁, N₀, M₂, _, A₂, e, p₀, hS, ⟨s₀, hs₀⟩, hSN, hfut, _, _, hone, hp₀, he, hcl, hCS, hst⟩ := exists_collision_future hA hG hv hQ hθ
  have G := hA.localInputs hS.1
  have hr : GX.CauchyReach.IsRoughCauchy C S₁ := ⟨hS.2.2.2.2.1, hS.2.2.2.2.2⟩
  obtain ⟨-, hs⟩ := GX.CauchyReach.sides G hr
  haveI : Nonempty N₀ := ⟨⟨s₀, hSN hs₀⟩⟩
  have hval := A₁.isIsometricEmbedding_restrictOpens N₀
  have hV₁ := hasClause_of_particles hA
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the relation of `M₁` in `N₀` is that of `M₂`
  have hup : ∀ m n : N₀, C.le ⊤ (m : M₁) n → ∃ γ, A₂.IsCurveV (KLe (-1)) γ ∧ γ 0 = e m ∧ γ 1 = e n := fun m n hmn => by
    obtain ⟨c, hc, h0, h1⟩ := (G.arc ⊤ le_rfl m n).1.1 hmn
    have hc1 := hc.causalCurveIn_Icc zero_le_one
    have hc2 : A₁.IsCurveV (KLe (-1)) c := hV₁ _ (InextensibleCurves.isCausalCurveOver_Icc_iff.1 ((InextensibleCurves.causalCurveIn_iff (by norm_num) hS.1).1 hc1))
    obtain ⟨g, hg, hg'⟩ := exists_inverse hval
    have h2 := hg' true c hc2 fun s hs => ⟨⟨c s, hfut m m.2 _ (h0 ▸ hc1.le_of_le i0 hs hs.1)⟩, rfl⟩
    refine ⟨_, dir_comp true he h2, ?_, ?_⟩
    · show e (g (c 0)) = e m; rw [h0, hg]
    · show e (g (c 1)) = e n; rw [h1, hg]
  have hdown : ∀ γ, A₂.IsCurveV (KLe (-1)) γ → ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b → ∀ m : N₀, γ a = e m → ∃ n : N₀, γ b = e n ∧ C.le ⊤ (m : M₁) n := by
    intro γ hγ a ha b hb hab m hm
    rcases hab.eq_or_lt with h | h
    · exact ⟨m, h ▸ hm, C.le_refl trivial⟩
    have hδ := isCurveV_comp_affine hγ ha.1 h hb.2
    have e0 : (fun r => γ (a + (b - a) * r)) 0 = e m := by simpa using hm
    have hδr := hst _ hδ.isCurve ⟨m, by rw [← hm]; simp⟩
    obtain ⟨g, hg, hg'⟩ := exists_inverse he
    have h2 : A₁.IsCurveV (KLe (-1)) _ := dir_comp true hval (hg' true _ hδ hδr)
    have h3 := ((InextensibleCurves.causalCurveIn_iff (by norm_num) hS.1).2 (InextensibleCurves.isCausalCurveOver_Icc_iff.2 h2.isCurve)).le_of_le i0 i1 zero_le_one
    obtain ⟨n, hn⟩ := hδr 1 i1
    have e1 : e n = γ b := by rw [hn]; simp
    refine ⟨n, e1.symm, ?_⟩
    have k0 : ((g ((fun r => γ (a + (b - a) * r)) 0) : N₀) : M₁) = m := by rw [e0, hg]
    have k1 : ((g ((fun r => γ (a + (b - a) * r)) 1) : N₀) : M₁) = n := by
      have e2 : (fun r => γ (a + (b - a) * r)) 1 = e n := hn.symm
      rw [e2, hg]
    rw [← k0, ← k1]; exact h3
  -- the causal future of a point after `S`
  obtain ⟨x₀, ⟨s', hs', hx₀'⟩, -⟩ := (hA.mem_Zminus_inter_Zplus hS.1 s₀).2 univ univ_mem
  have hx₀ : C.lt ⊤ s₀ x₀ := by rw [← show s' = s₀ from hs']; exact hx₀'
  have hx₀N : x₀ ∈ N₀ := hfut s₀ (hSN hs₀) _ (C.le_of_lt hx₀)
  set J : Set M₁ := C.Jplus ⊤ {x₀} with hJ
  have hJc : IsClosed J := (GX.CauchyReach.isClosed_Jplus_Jminus G hr x₀).1
  have hJS : Disjoint S₁ J := disjoint_left.2 fun y hy ⟨x, hx, hxy⟩ => by
    obtain rfl : x = x₀ := hx
    rcases hs.future _ _ hxy (Or.inr ⟨s₀, hs₀, hx₀⟩) with h | h
    · exact disjoint_left.1 hs.disjoint_future hy (h ▸ ⟨s₀, hs₀, hx₀⟩)
    · exact disjoint_left.1 hs.disjoint_future hy h
  set S₂ : Set M₂ := e '' (Subtype.val ⁻¹' S₁) with hS₂
  set Z : Set M₂ := e '' (Subtype.val ⁻¹' J) with hZ
  have hZc : IsClosed Z := by
    have hR := isClosed_reached hcl hCS hone.spacetime.1 (hasIsolatedInteractions_of_one hone) true
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    by_cases hzr : z ∈ range e
    · obtain ⟨n, rfl⟩ := hzr
      have hn : (n : M₁) ∉ J := fun h => hz ⟨n, h, rfl⟩
      refine mem_of_superset (he.isOpenEmbedding.isOpenMap.image_mem_nhds (continuous_subtype_val.continuousAt.preimage_mem_nhds (hJc.isOpen_compl.mem_nhds hn))) ?_
      rintro _ ⟨n', hn', rfl⟩ ⟨n'', hn'', e'⟩
      exact hn' (he.injective e' ▸ hn'')
    · have hzR : z ∉ reached true A₂ S₂ := by
        rintro ⟨γ, hγ, ⟨m, hm, h0⟩, rfl⟩
        exact hzr (hst γ (IsCurveV.isCurve hγ) (h0 ▸ mem_range_self m) 1 i1)
      refine mem_of_superset (hR.isOpen_compl.mem_nhds hzR) ?_
      rintro z' hz' ⟨n, ⟨x, hx, hxn⟩, rfl⟩
      obtain rfl : x = x₀ := hx
      obtain ⟨γ, hγ, h0, h1⟩ := hup ⟨s₀, hSN hs₀⟩ n (C.le_trans (C.le_of_lt hx₀) hxn)
      exact hz' ⟨γ, hγ, h0 ▸ ⟨_, hs₀, rfl⟩, h1⟩
  have hSZ : Disjoint S₂ Z := disjoint_left.2 fun z ⟨m, hm, h1⟩ ⟨n, hn, h2⟩ => disjoint_left.1 hJS hm (he.injective (h1.trans h2.symm) ▸ hn)
  -- the spacetime `M`
  set O : Opens M₂ := ⟨Zᶜ, hZc.isOpen_compl⟩ with hO
  have hp₀O : p₀ ∈ O := fun ⟨n, _, hn⟩ => hp₀ ⟨n, hn⟩
  haveI : Nonempty O := ⟨⟨p₀, hp₀O⟩⟩
  have hjO := A₂.isIsometricEmbedding_restrictOpens O
  have hrO : range (Subtype.val : O → M₂) = Zᶜ := Subtype.range_coe
  set A := A₂.restrictOpens O with hAdef
  set S : Set O := Subtype.val ⁻¹' S₂ with hSdef
  have hS₂O : S₂ ⊆ range (Subtype.val : O → M₂) := fun z hz => hrO ▸ fun h => disjoint_left.1 hSZ hz h
  have hstO : ∀ γ, dir false (A₂.IsCurveV (KLe (-1))) γ → γ 0 ∈ range (Subtype.val : O → M₂) → ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ range (Subtype.val : O → M₂) := by
    rw [hrO]
    rintro γ hγ h0 s hs ⟨m, ⟨x, hx, hxm⟩, hm⟩
    obtain ⟨n, h1, h2⟩ := hdown _ hγ (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ 1 i1 (by linarith [hs.1]) m (by rw [sub_sub_cancel]; exact hm.symm)
    rw [sub_self] at h1
    exact h0 ⟨n, ⟨x, hx, C.le_trans hxm h2⟩, h1.symm⟩
  have hCO : IsCauchySurfaceV A S := isCauchySurfaceV_part hcl hCS hjO hS₂O false hstO
  have hclO : HasClause A := hasClause_part hjO hcl
  have hneS : S.Nonempty := by
    obtain ⟨z, hz⟩ := hS₂O ⟨⟨s₀, hSN hs₀⟩, hs₀, rfl⟩
    exact ⟨z, by show (z : M₂) ∈ S₂; rw [hz]; exact ⟨⟨s₀, hSN hs₀⟩, hs₀, rfl⟩⟩
  have honeO : GX.SurgeryExample.IsOneInteractionSpacetime A ⟨p₀, hp₀O⟩ :=
    ⟨hone.spacetime.restrictOpens O, (isInteraction_iff_of_embedding hjO _).2 hone.interaction, fun x hx hne => by
      obtain ⟨L', tL, Γ', Δ', h1, h2⟩ := hone.particles x hx fun h => hne (Subtype.ext h)
      exact ⟨L', tL, Γ', Δ', h1.restrictOpens, h2⟩⟩
  -- the common part
  set U : Opens O := ⟨Subtype.val ⁻¹' range e, he.isOpenEmbedding.isOpen_range.preimage continuous_subtype_val⟩ with hUdef
  have hSU : S ⊆ U := fun z ⟨m, _, hm⟩ => ⟨m, hm⟩
  haveI : Nonempty U := let ⟨z, hz⟩ := hneS; ⟨⟨z, hSU hz⟩⟩
  have hjU := A.isIsometricEmbedding_restrictOpens U
  obtain ⟨V', k, hV', hk, hkv⟩ : ∃ (V' : Opens M₂) (k : V' → M₁), (V' : Set M₂) = range e ∧ (A₂.restrictOpens V').IsIsometricEmbedding A₁ k ∧ ∀ (z : V') (n : N₀), e n = z → k z = n := by
    obtain ⟨k, k1, k2⟩ := he.exists_range_comp hval
    exact ⟨he.rangeOpens, k, rfl, k1, fun z n h => by rw [show z = ⟨e n, mem_range_self n⟩ from Subtype.ext h.symm]; exact k2 n⟩
  have hkU : (A.restrictOpens U).IsIsometricEmbedding A₁ (k ∘ Set.codRestrict ((Subtype.val : O → M₂) ∘ (Subtype.val : U → O)) V' fun u => hV'.ge u.2) :=
    hk.comp ((hjO.comp hjU).codRestrict V' fun u => hV'.ge u.2)
  set f : U → M₁ := k ∘ Set.codRestrict ((Subtype.val : O → M₂) ∘ (Subtype.val : U → O)) V' fun u => hV'.ge u.2 with hf
  have hfv : ∀ (u : U) (n : N₀), e n = ((u : O) : M₂) → f u = n := fun u n h => hkv _ n h
  have hUp : (A.restrictOpens U).IsParticleStructure := CauchyPrinted.isParticleStructure_of_isIsometricEmbedding hA hkU
  have hfS : f '' (Subtype.val ⁻¹' S) = S₁ := by
    ext x
    constructor
    · rintro ⟨u, ⟨n, hn, h1⟩, rfl⟩; rw [hfv u n h1]; exact hn
    · intro hx
      obtain ⟨z, hz⟩ := hS₂O ⟨⟨x, hSN hx⟩, hx, rfl⟩
      exact ⟨⟨z, ⟨⟨x, hSN hx⟩, hz.symm⟩⟩, ⟨⟨x, hSN hx⟩, hx, hz.symm⟩, hfv _ ⟨x, hSN hx⟩ hz.symm⟩
  have hstU : ∀ γ, A.IsCurveV (KLe (-1)) γ → γ 0 ∈ U → ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U := fun γ hγ h0 s hs =>
    hst _ (IsCurveV.isCurve (dir_comp true hjO hγ)) h0 s hs
  have hrU : range (Subtype.val : U → O) = U := Subtype.range_coe
  have hI := hasIsolatedInteractions_of_one honeO
  have h : IsExtensionData true A S (A.restrictOpens U) Subtype.val ((A.restrictOpens U).adsParticleCausality hUp) A₁ C f :=
    .of (b := true) honeO.spacetime.1 hI hclO hCO hneS hjU (hrU.symm ▸ hSU) (by rw [hrU]; exact hstU)
      ((A.restrictOpens U).adsParticleCausality_toPrecausality hUp) hA hkU (hfS.symm ▸ hS)
  refine ⟨O, inferInstance, inferInstance, inferInstance, A, ⟨p₀, hp₀O⟩, S, U, hUp, f, honeO, hI, hclO, hCO, hneS, hSU, hstU, ?_, h, h.isExtension, ?_⟩
  · rintro ⟨S₀, k1, k2⟩
    have k3 := isCompact_of_isCauchySurfaceFor hA k1 hS k2
    have k4 : IsCompact S₂ := (hval.isOpenEmbedding.isInducing.isCompact_preimage_iff (Subtype.range_coe.symm ▸ hSN) |>.2 k3).image he.isOpenEmbedding.continuous
    exact hjO.isOpenEmbedding.isInducing.isCompact_preimage_iff hS₂O |>.2 k4
  · have hx₀F : x₀ ∈ h.ahead := Or.inr ⟨s₀, by show s₀ ∈ f '' _; rw [hfS]; exact hs₀, hx₀⟩
    refine ⟨h.fromN ⟨x₀, hx₀F⟩, ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨u, -, hu⟩ := (h.isExtension.glue _ _).1 hx
    obtain ⟨n, hn⟩ := u.2
    have h1 : (n : M₁) = x₀ := (hfv u n hn).symm.trans hu
    exact u.1.2 ⟨n, ⟨x₀, rfl, by rw [h1]; exact C.le_refl trivial⟩, hn⟩

/-- **Instance**, a compact Cauchy surface (l.2578): `M` has one interaction, `S` is a compact Cauchy surface after it, and `exists_data_maximal` applies: the extension of `M` with
the maximal extension `N` of `(U, S)`. The spacetime at the start is `ℝ × Q`, `Q` a hyperbolic sphere with three cone points of angle `π/2`. -/
theorem instance_extension_compact :
    ∃ (M : Type) (_ : TopologicalSpace M) (A : SingularKStructure (-1) M) (p₀ : M) (S : Set M) (U : Opens M) (hU : (A.restrictOpens U).IsParticleStructure)
      (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : SecondCountableTopology N) (B : SingularKStructure (-1) N) (D : Causal.Causality N) (f : U → N)
      (h : IsExtensionData true A S (A.restrictOpens U) Subtype.val ((A.restrictOpens U).adsParticleCausality hU) B D f),
      T2Space M ∧ IsOneInteractionSpacetime A p₀ ∧ IsCompact S ∧ B.IsMaximalCauchy D (f '' (Subtype.val ⁻¹' S)) ∧ IsExtension h h.str h.fromM h.fromN ∧
      IsSingularAdSSpacetime h.Space h.str := by
  obtain ⟨Q, _, A₁, C, S₀, h1, h2, h3, h4, ⟨p, hp⟩, h6, h7, -⟩ := GX.SmoothTimeFunction.exists_smoothTimeFunction_instance_compact
  haveI := h1; haveI := h2
  obtain ⟨L, _, Γ, Δ, k1, k2, k3⟩ := h3 p hp
  obtain ⟨M, _, _, _, A, p₀, S, U, hU, f, a1, a2, a3, a4, a5, a6, a7, a8, -⟩ := exists_extension_of_collision h4 ⟨S₀, h6⟩ k1 k2 k3
  obtain ⟨N, _, _, _, B, D, f', b1, b2⟩ := exists_data_maximal true a1.spacetime.1 a2 a3 a4 a5 (a8 ⟨S₀, h6, h7⟩) a6 hU a7
  exact ⟨M, _, A, p₀, S, U, hU, N, _, _, _, B, D, f', b1, inferInstance, a1, a8 ⟨S₀, h6, h7⟩, b2, b1.isExtension, b1.isExtension.spacetime a1.spacetime⟩

/-- **Instance**, where the extension is larger than `M`, and `N` is explicit: `N = ℝ × HypPlaneCone θ`, every `θ ∈ ]0, 2π[`, `p = (0, apex)`. -/
theorem instance_extension {θ : ℝ} (h0 : 0 < θ) (h2 : θ < 2 * Real.pi) : haveI : Fact (0 < θ) := ⟨h0⟩
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M) (_ : T2Space (ℝ × HypPlaneCone θ)) (_ : SecondCountableTopology (ℝ × HypPlaneCone θ))
      (A : SingularKStructure (-1) M) (p₀ : M) (S : Set M) (U : Opens M) (hU : (A.restrictOpens U).IsParticleStructure) (f : U → ℝ × HypPlaneCone θ)
      (h : IsExtensionData true A S (A.restrictOpens U) Subtype.val ((A.restrictOpens U).adsParticleCausality hU) (HypPlaneCone.selfConeStructure θ).fuchsK
        (Causal.staticCausality (HypPlaneCone θ)) f), IsOneInteractionSpacetime A p₀ ∧ IsExtension h h.str h.fromM h.fromN ∧ ∃ z, z ∉ range h.fromM := by
  haveI : Fact (0 < θ) := ⟨h0⟩
  obtain ⟨a1, a2, a3, -, a4, -, -, ⟨L, _, Γ, Δ, a6, a7, a8⟩, -⟩ := GX.SurgeryCorollary.surgery_corollary_smooth_instance θ h0
  haveI := a1; haveI := a2
  obtain ⟨M, _, _, _, A, p₀, S, U, hU, f, b1, -, -, -, -, -, -, -, h, b2, b3⟩ := exists_extension_of_collision a3 ⟨_, a4.1⟩ a6 a7 (a8.trans_lt h2)
  exact ⟨M, _, inferInstance, inferInstance, a1, a2, A, p₀, S, U, hU, f, h, b1, b2, b3⟩

end Instance

end GX.InteractionExtension
