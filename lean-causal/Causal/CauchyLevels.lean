import Causal.Geroch
import Causal.StrongCausalityCriteria

/-!
# The levels of a Cauchy time function

Layer 1. Target `T-abs-no-splitting`, with a lemma asked by the audit of Chapter 4 of the lecture notes. No label of ETT is certified by
this file. Cited: `theo:geroch` — `ETT.tex:1256`, whose proof of (ii) ⇒ (iii) takes the level `T⁻¹(0)`.

`Causal.Geroch` has the level `0` (`Causality.IsCauchyTimeFunction.isCauchySurface`, `Causality.geroch_i_imp_iii`); here every level `T⁻¹(s)`.
`IsCauchyTimeFunction.isCauchySurface_level` was in `Causal.Flat.SplittingFull`, above the flat models, where it is used; it is here with the same name
and the same hypotheses.

## What is proved (no `sorry` in this file)

* `IsTimeFunction.sub_const`, `IsCauchyTimeFunction.sub_const`: `T - s` is a (Cauchy) time function with `T`.
* **`IsCauchyTimeFunction.isCauchySurface_level`**: every level of a Cauchy time function strictly increasing along `≤` is a Cauchy surface,
  under the hypotheses of the library for the level `0`.
* **`isCauchySurface_gerochTime_level`**: every level of `log(μ₋(J⁻(x)) / μ₊(J⁺(x)))`, under the hypotheses of `theo:geroch`.
* **`IsTimeFunction.isCauchyTimeFunction_of_isCompact`**: a time function whose slabs `T⁻¹([a, b])` are compact is a Cauchy time function, if `M` is
  globally hyperbolic, tarentin, causally arc-connected and without end point.

## SCOPE (disclosed)

* Strongly causal, causal arcs and « no end point » are not needed in `isCauchySurface_level`:
  `IsCauchyTimeFunction.isCauchySurface_level_of_strict` (`Causal.GerochComplete.Curves`, above this module).
* Strictness along `≤` cannot be dropped: `Causal.minkowski2_dec15` has a Cauchy time function whose level `0` is not a Cauchy surface.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter MeasureTheory

universe u

variable {M : Type u} [TopologicalSpace M]

namespace Causality

variable {C : Causality M} {T : M → ℝ}

/-- `T - s` is a time function if `T` is one. -/
theorem IsTimeFunction.sub_const (hT : C.IsTimeFunction T) (s : ℝ) : C.IsTimeFunction fun x => T x - s := by
  have key : ∀ (U : Opens ℝ) (V : Opens M), (V : Set M) = (fun x => T x - s) ⁻¹' U →
      (V : Set M) = T ⁻¹' (U.comap ⟨fun t => t - s, by fun_prop⟩ : Opens ℝ) := fun U V hV => hV
  have hIcc : ∀ (U : Opens ℝ) {a b : ℝ}, Icc a b ⊆ ((U.comap ⟨fun t => t - s, by fun_prop⟩ : Opens ℝ) : Set ℝ) →
      Icc (a - s) (b - s) ⊆ (U : Set ℝ) := fun U a b h r hr => by
    have := h (show r + s ∈ Icc a b from ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    simpa using this
  refine ⟨hT.continuous.sub continuous_const, ?_, fun U V hV x y hxy => ?_, fun U V hV x y hxy => ?_⟩
  · exact (Homeomorph.subRight s).isOpenMap.comp hT.isOpenMap
  · obtain ⟨h1, h2⟩ := timelikeLine_le.1 (hT.map_le _ V (key U V hV) hxy)
    exact timelikeLine_le.2 ⟨sub_le_sub_right h1 s, hIcc U h2⟩
  · obtain ⟨h1, h2⟩ := timelikeLine_lt.1 (hT.map_lt _ V (key U V hV) hxy)
    exact timelikeLine_lt.2 ⟨sub_lt_sub_right h1 s, hIcc U h2⟩

/-- `T - s` is a Cauchy time function if `T` is one. -/
theorem IsCauchyTimeFunction.sub_const (hT : C.IsCauchyTimeFunction T) (s : ℝ) : C.IsCauchyTimeFunction fun x => T x - s :=
  ⟨hT.1.sub_const s, fun c hc => ⟨tendsto_atBot_add_const_right _ (-s) (hT.2 c hc).1, tendsto_atTop_add_const_right _ (-s) (hT.2 c hc).2⟩⟩

/-- **Every level of a strict Cauchy time function is a Cauchy surface.** -/
theorem IsCauchyTimeFunction.isCauchySurface_level [T1Space M] (hC : C.CausallyArcConnected) (hSC : C.StronglyCausal)
    (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p}) (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) (hT : C.IsCauchyTimeFunction T)
    (hstrict : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) (s : ℝ) : C.IsCauchySurface (T ⁻¹' {s}) := by
  have h := (hT.sub_const s).isCauchySurface hC hSC hJm hJp fun x y hxy hne => sub_lt_sub_right (hstrict x y hxy hne) s
  have h2 : (fun x => T x - s) ⁻¹' {0} = T ⁻¹' {s} := by ext x; simp [sub_eq_zero]
  rwa [h2] at h

/-- **Every level of the clock of Geroch is a Cauchy surface**, under the hypotheses of `geroch_i_imp_iii`. -/
theorem isCauchySurface_gerochTime_level [T2Space M] [FirstCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μp μm : Measure M}
    (hμp : C.AdmissibleFuture μp) (hμm : C.AdmissiblePast μm) (hT : C.Tarentin) (hC : C.CausallyArcConnected)
    (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p}) (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) (hG : C.GloballyHyperbolic) (s : ℝ) :
    C.IsCauchySurface (gerochTime C μp μm ⁻¹' {s}) :=
  (hG.isCauchyTimeFunction_gerochTime hμp hμm hT hC hJm hJp).isCauchySurface_level hC (hG.stronglyCausal hT) hJm hJp
    (fun _ _ hxy hne => gerochTime_lt hμp hμm hT hG hJm hJp hxy hne) s

/-- **A time function with compact slabs is a Cauchy time function**: an inextensible curve leaves the slab, and `T` is monotone on it. -/
theorem IsTimeFunction.isCauchyTimeFunction_of_isCompact [T2Space M] (hT : C.IsTimeFunction T) (hK : ∀ a b, IsCompact (T ⁻¹' Icc a b))
    (hG : C.GloballyHyperbolic) (hTar : C.Tarentin) (hC : C.CausallyArcConnected) (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p})
    (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) : C.IsCauchyTimeFunction T := by
  refine ⟨hT, fun c hc => ?_⟩
  have hmono : ∀ {s t : ℝ}, s ≤ t → T (c s) ≤ T (c t) := fun {s t} hst =>
    (timelikeLine_le.1 (hT.map_le ⊤ ⊤ rfl (hc.1.le_of_le trivial trivial hst))).1
  have hout := fun K (hK : IsCompact K) => hc.forall_notMem_of_isCompact hC hG.1 (hG.stronglyCausal hTar)
    (fun x => hG.isClosed_Jplus_singleton hTar x) (fun x => hG.isClosed_Jminus_singleton hTar x) hJm hJp hK
  constructor
  · refine tendsto_atBot.2 fun b => ?_
    obtain ⟨-, t₁, -, h1⟩ := hout _ (hK b (T (c 0)))
    filter_upwards [eventually_le_atBot (min t₁ 0)] with t ht
    by_contra hlt
    exact h1 t trivial (ht.trans (min_le_left _ _)) ⟨(not_le.1 hlt).le, hmono (ht.trans (min_le_right _ _))⟩
  · refine tendsto_atTop.2 fun b => ?_
    obtain ⟨⟨t₁, -, h1⟩, -⟩ := hout _ (hK (T (c 0)) b)
    filter_upwards [eventually_ge_atTop (max t₁ 0)] with t ht
    by_contra hlt
    exact h1 t trivial ((le_max_left _ _).trans ht) ⟨hmono ((le_max_right _ _).trans ht), (not_le.1 hlt).le⟩

end Causality

end Causal
