import GX.BBS.TimelikeCausality

/-!
# BBS § 6, the flat comparison: the chain precausality of every singular κ-structure is absolutely minimal on every open set, and one sheet of `X_0` is a regular κ = 0 structure on `ℝ^{1,2}` whose Causality is lean-causal's `Causal.minkowski 2`, so the slice `t = 0` is a Cauchy surface

Target `T-bbs-s6-flat-sheet` (`roadmap/roadmap.toml`; research target, kind `research`, on
SingularCausality's SCOPE (c); DEC-213, DEC-214). Source `papers/bbs/legacy/labeled/colI_v1.tex`,
l.2266–2268 (prose) and l.2450–2452 (`bbsdef:space_like_surface_cauchy_surface`, whose
non-vacuity instance this file supplies; the definition itself is T-bbs-s6-cauchy-defs). Imports the
strict `GX.BBS.TimelikeCausality` (so `GX.BBS.SingularCausality`, `GX.BBS.Achronal`, and through
them lean-causal's `Causal.Generated`, `Causal.Flat.Form`, `Causal.Flat.Achronal`,
`Causal.Flat.IsomCausal`, `Causal.GXStructure`; DEC-33: a BBS module imports no `Causal.*`
directly, kb/0030). **No label is certified, so nothing is marked**: l.2266–2268 is prose and the
Cauchy-surface definition belongs to another target.

> We already observed in section~\ref{sub.futpast} that the usual notions of causality (causal
> curves, future, past, time functions...) in regular Lorentzian manifolds still hold.
> (l.2266–2268)

> A space-like surface $S$ is a Cauchy surface if it is acausal and intersects every inextendible
> causal curve in $M$. (l.2451)

## Main declarations

* **Subdivision** (§ 1): `GX.exists_subdivision` (an open cover of `[0, 1]` has a uniform
  subdivision `k/n` each of whose pieces lies in one member: the Lebesgue number lemma) and
  `GX.transGen_of_subdivision` (consecutive steps chain).
* **Absolute minimality, every κ, every singular structure** (§ 2, DEC-214 factorised):
  `GX.curvePrecausality_absolutelyMinimalOn` for every class of curves closed under affine sub-arcs;
  `GX.SingularChartStructure.precausality_absolutelyMinimalOn` (every open `W`),
  `…precausality_absolutelyMinimal`, and the same for `regularCausality` and
  `adsTimelikeCausality` (`…regularCausality_absolutelyMinimalOn`,
  `…adsTimelikeCausality_absolutelyMinimalOn`).
* **One sheet of `X_0`** (§ 3): `GX.sheetChart : 𝕄 → X_0`, `w ↦ (1, w)` (source `univ`, target the
  open sheet `x₀ = 1`); `GX.sheetStructure : SingularKStructure 0 𝕄` (no singular point, one
  chart); `GX.sheetCausality := sheetStructure.regularCausality hasChords_zero rfl`.
* **The comparison** (§ 4): `GX.kle_zero_one_iff`, `GX.klt_zero_one_iff` (`KLe 0`, `KLt 0` on the
  sheet are lean-causal's cones); `GX.sheet_le_top_of_isCurve`, `GX.sheet_lt_top_of_isCurve` (a
  causal / time-like curve of the sheet relates its ends in `minkowski 2`);
  `GX.sheetCausality_le_iff_of_convex`, `GX.sheetCausality_lt_iff_of_convex` (on a convex open set
  the relations are the cones); **`GX.sheetCausality_eq_minkowski : sheetCausality =
  Causal.minkowski 2`**.
* **The Cauchy slice** (§ 5): `GX.sheetCausality_isCauchySurface_slice` (`{p | p.1 = 0}` is a
  Cauchy surface of `sheetCausality`, from `Causal.Flat.isCauchySurface_graph_zero`),
  `GX.sheetStructure_isAcausal_slice` (acausal for FutPast's causal curves); instances
  `GX.sheet_slice_nonempty`, `GX.sheetCausality_lt_instance` (`(0, 0) ≪ (1, 0)`).

## Hypothesis checklist

| roadmap row | here |
|---|---|
| (1) every κ, every `A`, every open `W` | ✓ carried, no hypothesis (`precausality_absolutelyMinimalOn`) |
| (2) `sheetChart` source `univ`, target the sheet `x₀ = 1` | ✓ |
| (3) on a convex open `V`, both relations are the cones | ✓ (`sheetCausality_le_iff_of_convex`, `…_lt_…`) |
| (4) `sheetCausality = Causal.minkowski 2` | ✓ (`eq_of_agree_on_basis` on the convex open sets) |
| (5) the slice `t = 0` is a Cauchy surface, and acausal for FutPast's curves | ✓ |

## SCOPE (disclosed)

* **Reading (DEC-267 (b), delegated under DEC-213: definitional, factorisation)**: the flat comparison
  of record is on **one** sheet of `X_0 = {x₀ = ±1}`, the other being its image under
  `x₀ ↦ −x₀`; lean-causal's `minkowski 2` is then literally the § 6 Causality of a regular flat
  κ-structure, so lean-causal's Cauchy theory applies to the singular κ-layer unchanged.
* **Not here**: the § 6.4 definitions (T-bbs-s6-cauchy-defs), so `bbsdef:space_like_surface_cauchy_surface`
  is not stated here; the comparison on the whole two-sheeted `X_0`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal `51cbb00`
through `GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology Relation

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. Uniform subdivisions of `[0, 1]` -/

section Subdivision

/-- The pieces of a uniform subdivision: `0 ≤ k/n < (k+1)/n ≤ 1` for `k < n`. -/
theorem subdiv_bounds {n k : ℕ} (hn : 0 < n) (hk : k < n) :
    0 ≤ (k : ℝ) / n ∧ (k : ℝ) / n < ((k : ℝ) + 1) / n ∧ ((k : ℝ) + 1) / n ≤ 1 := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hk' : (k : ℝ) + 1 ≤ n := by
    have : k + 1 ≤ n := hk
    exact_mod_cast this
  exact ⟨by positivity, (div_lt_div_iff_of_pos_right hnpos).2 (by linarith),
    (div_le_one hnpos).2 hk'⟩

/-- **A uniform subdivision subordinate to an open cover of `[0, 1]`** (the Lebesgue number
lemma): some `n ≥ 1` has every piece `[k/n, (k+1)/n]`, `k < n`, inside one member of the cover. -/
theorem exists_subdivision {ι : Type*} (c : ι → Set ℝ) (hc : ∀ i, IsOpen (c i))
    (hcov : Icc (0 : ℝ) 1 ⊆ ⋃ i, c i) :
    ∃ n : ℕ, 0 < n ∧ ∀ k < n, ∃ i, Icc ((k : ℝ) / n) (((k : ℝ) + 1) / n) ⊆ c i := by
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hc hcov
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  refine ⟨m + 1, m.succ_pos, fun k hk => ?_⟩
  obtain ⟨ha, -, hb⟩ := subdiv_bounds m.succ_pos hk
  obtain ⟨i, hi⟩ := hball _ ⟨ha, (le_of_lt (lt_of_lt_of_le (subdiv_bounds m.succ_pos hk).2.1
    hb))⟩
  refine ⟨i, fun y hy => hi ?_⟩
  have e : ((k : ℝ) + 1) / ((m + 1 : ℕ) : ℝ) = (k : ℝ) / ((m + 1 : ℕ) : ℝ) +
      1 / ((m + 1 : ℕ) : ℝ) := by ring
  have hm' : 1 / ((m + 1 : ℕ) : ℝ) < δ := by push_cast; exact hm
  have hy2 := hy.2
  rw [e] at hy2
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hy.1]

/-- **Consecutive steps chain**: steps from `f (k/n)` to `f ((k+1)/n)`, `k < n`, `n ≥ 1`, give a
chain from `f 0` to `f 1`. -/
theorem transGen_of_subdivision {α : Type*} {r : α → α → Prop} (f : ℝ → α) {n : ℕ} (hn : 0 < n)
    (h : ∀ k < n, r (f ((k : ℝ) / n)) (f (((k : ℝ) + 1) / n))) : TransGen r (f 0) (f 1) := by
  have key : ∀ m : ℕ, m + 1 ≤ n → TransGen r (f 0) (f (((m : ℝ) + 1) / n)) := by
    intro m
    induction m with
    | zero => intro hm; exact TransGen.single (by simpa using h 0 hn)
    | succ m ih =>
      intro hm
      have := h (m + 1) hm
      push_cast at this ⊢
      exact (ih (by omega)).tail this
  have := key (n - 1) (by omega)
  have e : (((n - 1 : ℕ) : ℝ) + 1) / n = 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel, div_self (Nat.cast_pos.2 hn).ne']
  rwa [e] at this

end Subdivision

/-! ## 2. Absolute minimality of the chain precausality -/

section AbsMin

variable {M : Type*} [TopologicalSpace M]

theorem continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_id.min continuous_const)

/-- **One curve localises along any open cover** (every class `Γ` of curves continuous on `[0, 1]`
and closed under affine sub-arcs): a `Γ`-curve inside `V` is a chain of `Γ`-curves each inside
some `V ∩ O`, `O` in a family covering `V` — cut along a Lebesgue number of the cover of `[0, 1]`
by the preimages. -/
theorem curveJoin_localize {Γ : (ℝ → M) → Prop}
    (hcont : ∀ γ, Γ γ → ContinuousOn γ (Icc 0 1))
    (haff : ∀ γ, Γ γ → ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → Γ fun s => γ (a + (b - a) * s))
    {S : Set (TopologicalSpace.Opens M)} {V : TopologicalSpace.Opens M}
    (hS : ∀ x ∈ V, ∃ O ∈ S, x ∈ O) {x y : M} (h : CurveJoin Γ V x y) :
    TransGen (fun a b => ∃ O ∈ S, TransGen (CurveJoin Γ (V ⊓ O : TopologicalSpace.Opens M)) a b)
      x y := by
  obtain ⟨γ, hγ, hV, rfl, rfl⟩ := h
  have hg : Continuous fun s => γ (clamp01 s) :=
    (hcont γ hγ).comp_continuous continuous_clamp01 clamp01_mem
  let c : S → Set ℝ := fun O => (fun s => γ (clamp01 s)) ⁻¹' (O.1 : Set M)
  have hc : ∀ O, IsOpen (c O) := fun O => O.1.isOpen.preimage hg
  have hcov : Icc (0 : ℝ) 1 ⊆ ⋃ O, c O := fun s hs => by
    obtain ⟨O, hO, hsO⟩ := hS (γ s) (hV s hs)
    refine mem_iUnion.2 ⟨⟨O, hO⟩, ?_⟩
    show γ (clamp01 s) ∈ (O : Set M)
    rw [clamp01_of_mem hs]; exact hsO
  obtain ⟨n, hn, hsub⟩ := exists_subdivision c hc hcov
  refine transGen_of_subdivision γ hn fun k hk => ?_
  obtain ⟨⟨O, hO⟩, hkO⟩ := hsub k hk
  obtain ⟨ha, hab, hb⟩ := subdiv_bounds hn hk
  refine ⟨O, hO, TransGen.single ⟨_, haff γ hγ _ _ ha hab hb, fun s hs => ?_, by simp, by simp⟩⟩
  have ht := affine_mem_Icc ha hab hb hs
  have htab : (k : ℝ) / n + (((k : ℝ) + 1) / n - (k : ℝ) / n) * s ∈
      Icc ((k : ℝ) / n) (((k : ℝ) + 1) / n) :=
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hO' := hkO htab
  simp only [c, mem_preimage, clamp01_of_mem ht] at hO'
  exact ⟨hV _ ht, hO'⟩

/-- **A chain of curves localises along any open cover.** -/
theorem transGen_curveJoin_localize {Γ : (ℝ → M) → Prop}
    (hcont : ∀ γ, Γ γ → ContinuousOn γ (Icc 0 1))
    (haff : ∀ γ, Γ γ → ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → Γ fun s => γ (a + (b - a) * s))
    {S : Set (TopologicalSpace.Opens M)} {V : TopologicalSpace.Opens M}
    (hS : ∀ x ∈ V, ∃ O ∈ S, x ∈ O) {x y : M} (h : TransGen (CurveJoin Γ V) x y) :
    TransGen (fun a b => ∃ O ∈ S, TransGen (CurveJoin Γ (V ⊓ O : TopologicalSpace.Opens M)) a b)
      x y := by
  induction h with
  | single hxy => exact curveJoin_localize hcont haff hS hxy
  | tail _ hbc ih => exact ih.trans (curveJoin_localize hcont haff hS hbc)

/-- **The precausality of a class of curves closed under sub-arcs is absolutely minimal on every
open set** (DEC-214, one construction). -/
theorem curvePrecausality_absolutelyMinimalOn {Γle Γlt : (ℝ → M) → Prop}
    (hconst : ∀ x : M, Γle fun _ => x)
    (hcle : ∀ γ, Γle γ → ContinuousOn γ (Icc 0 1))
    (hale : ∀ γ, Γle γ → ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → Γle fun s => γ (a + (b - a) * s))
    (hclt : ∀ γ, Γlt γ → ContinuousOn γ (Icc 0 1))
    (halt : ∀ γ, Γlt γ → ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → Γlt fun s => γ (a + (b - a) * s))
    (W : TopologicalSpace.Opens M) :
    (curvePrecausality Γle Γlt hconst).AbsolutelyMinimalOn W := by
  intro S hS V hV x y
  have hS' : ∀ z ∈ V, ∃ O ∈ S, z ∈ O := fun z hz => hS z (hV hz)
  exact ⟨fun h => transGen_curveJoin_localize hcle hale hS' h,
    fun h => transGen_curveJoin_localize hclt halt hS' h⟩

namespace SingularChartStructure

variable {κ : ℝ} (A : SingularKStructure κ M)

/-- **The precausality of every singular κ-structure is absolutely minimal on every open set**
(every `κ`, every singular set): each curve of a chain is cut along a Lebesgue number, its sub-arcs
are curves of `A` (`IsCurve.comp_affine`). -/
theorem precausality_absolutelyMinimalOn (W : TopologicalSpace.Opens M) :
    A.precausality.AbsolutelyMinimalOn W :=
  curvePrecausality_absolutelyMinimalOn A.isCurve_const (fun _ h => h.1)
    (fun _ h _ _ ha hab hb => h.comp_affine ha hab hb) (fun _ h => h.1)
    (fun _ h _ _ ha hab hb => h.comp_affine ha hab hb) W

/-- **… and absolutely minimal** (`def:topological_space_causality_absolutely` of ETT). -/
theorem precausality_absolutelyMinimal : A.precausality.AbsolutelyMinimal :=
  Causal.Precausality.absolutelyMinimal_iff.2 (A.precausality_absolutelyMinimalOn ⊤)

theorem regularCausality_absolutelyMinimalOn (hκ : HasChords κ) (hA : A.sing = ∅)
    (W : TopologicalSpace.Opens M) : (A.regularCausality hκ hA).AbsolutelyMinimalOn W :=
  A.precausality_absolutelyMinimalOn W

theorem adsTimelikeCausality_absolutelyMinimalOn (B : SingularKStructure (-1) M)
    (hB : B.HasTimelikeLines) (W : TopologicalSpace.Opens M) :
    (B.adsTimelikeCausality hB).AbsolutelyMinimalOn W :=
  B.precausality_absolutelyMinimalOn W

end SingularChartStructure

end AbsMin

/-! ## 3. One sheet of `X_0` -/

section Sheet

theorem fst_eq_one_iff_pos {q : kModel 0 2} : (q : KAmb 2).1 = 1 ↔ 0 < (q : KAmb 2).1 := by
  have h2 := fst_sq_of_mem_kModel_zero q.2
  constructor
  · intro h; rw [h]; norm_num
  · intro h
    have : ((q : KAmb 2).1 - 1) * ((q : KAmb 2).1 + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · linarith

/-- **The sheet chart** `𝕄 → X_0`, `w ↦ (1, w)` (`GX.flatPt`), onto the open sheet `x₀ = 1`. -/
def sheetChart : OpenPartialHomeomorph 𝕄 (kModel 0 2) where
  toFun := flatPt
  invFun q := (q : KAmb 2).2
  source := univ
  target := {q | (q : KAmb 2).1 = 1}
  map_source' _ _ := rfl
  map_target' _ _ := mem_univ _
  left_inv' _ _ := rfl
  right_inv' q hq := Subtype.ext (Prod.ext (Eq.symm hq) rfl)
  open_source := isOpen_univ
  open_target := by
    have : {q : kModel 0 2 | (q : KAmb 2).1 = 1} = {q : kModel 0 2 | 0 < (q : KAmb 2).1} :=
      Set.ext fun _ => fst_eq_one_iff_pos
    rw [this]
    exact isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)
  continuousOn_toFun := continuous_flatPt.continuousOn
  continuousOn_invFun := (continuous_snd.comp continuous_subtype_val).continuousOn

theorem sheetChart_apply (w : 𝕄) : (sheetChart w : KAmb 2) = (1, w) := rfl

/-- **One sheet of `X_0` as a regular κ = 0 structure on `ℝ^{1,2}`**: no singular point, the one
chart `sheetChart`. -/
def sheetStructure : SingularKStructure 0 𝕄 where
  sing := ∅
  atlas := {sheetChart}
  compatible := by
    intro e he e' he'
    rw [mem_singleton_iff] at he he'
    subst he he'
    exact symm_trans_mem_gxGroupoid fun _ _ =>
      ⟨1, Eventually.of_forall fun z => (one_smul _ _).symm⟩
  support_eq := by
    ext x
    simp only [compl_empty, mem_univ, iff_true]
    exact mem_support.2 ⟨_, mem_singleton _, mem_univ x⟩

/-- **The § 6 Causality of the sheet**: the regular causality of `sheetStructure`
(`hasChords_zero`). -/
def sheetCausality : Causal.Causality 𝕄 :=
  sheetStructure.regularCausality hasChords_zero rfl

theorem sheetCausality_toPrecausality :
    sheetCausality.toPrecausality = sheetStructure.precausality := rfl

end Sheet

/-! ## 4. The comparison with `Causal.minkowski 2` -/

section Compare

/-- **`KLe 0` on the sheet is lean-causal's future causal cone.** -/
theorem kle_zero_one_iff {a b : 𝕄} :
    KLe 0 ((1 : ℝ), a) ((1 : ℝ), b) ↔ Causal.Flat.IsFutureCausal (b - a) := by
  rw [kle_zero_iff (a := ((1 : ℝ), a)) (b := ((1 : ℝ), b)) (flatPt a).2 (flatPt b).2]
  constructor
  · rintro ⟨-, h1, h2⟩
    refine ⟨?_, h1⟩
    simp only [one_mul] at h2
    rw [Prod.fst_sub]; linarith
  · rintro ⟨h2, h1⟩
    refine ⟨rfl, h1, ?_⟩
    rw [Prod.fst_sub] at h2
    simp only [one_mul]; linarith

/-- **`KLt 0` on the sheet is lean-causal's open future time-like cone.** -/
theorem klt_zero_one_iff {a b : 𝕄} :
    KLt 0 ((1 : ℝ), a) ((1 : ℝ), b) ↔ Causal.Flat.IsFutureTimelike (b - a) := by
  rw [klt_zero_iff (a := ((1 : ℝ), a)) (b := ((1 : ℝ), b)) (flatPt a).2 (flatPt b).2]
  constructor
  · rintro ⟨-, h1, h2⟩
    refine ⟨?_, h1⟩
    simp only [one_mul] at h2
    rw [Prod.fst_sub]; linarith
  · rintro ⟨h2, h1⟩
    refine ⟨rfl, h1, ?_⟩
    rw [Prod.fst_sub] at h2
    simp only [one_mul]; linarith

/-- A path of `𝕄` all of whose ordered pairs on `[0, 1]` are `R`-related on the sheet is an
`R`-curve of `sheetStructure`. -/
theorem sheet_isCurve_of {R : KAmb 2 → KAmb 2 → Prop} {γ : ℝ → 𝕄} (hc : ContinuousOn γ (Icc 0 1))
    (h : ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1, s₁ < s₂ → R ((1 : ℝ), γ s₁) ((1 : ℝ), γ s₂)) :
    sheetStructure.IsCurve R γ :=
  ⟨hc, fun _ _ _ => ⟨sheetChart, mem_singleton _, 1, one_pos, fun s₁ h₁ =>
    ⟨mem_univ _, fun s₂ h₂ h12 => h s₁ h₁.2 s₂ h₂.2 h12⟩⟩,
    fun _ _ hl => absurd hl.1 (notMem_empty _)⟩

/-- The windows of a curve of `sheetStructure`. -/
theorem sheet_window {R : KAmb 2 → KAmb 2 → Prop} {γ : ℝ → 𝕄} (h : sheetStructure.IsCurve R γ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ ε > 0, ∀ s₁ ∈ parWin s ε, ∀ s₂ ∈ parWin s ε, s₁ < s₂ → R ((1 : ℝ), γ s₁) ((1 : ℝ), γ s₂) := by
  obtain ⟨e, he, ε, hε, hw⟩ := h.2.1 s hs (notMem_empty _)
  change e ∈ ({sheetChart} : Set _) at he
  rw [mem_singleton_iff] at he
  subst he
  exact ⟨ε, hε, fun s₁ h₁ s₂ h₂ h12 => (hw s₁ h₁).2 s₂ h₂ h12⟩

/-- **A curve of the sheet relates its ends** for every transitive relation `P` of `𝕄` which
`R` implies on the sheet: windows, a Lebesgue subdivision, transitivity. -/
theorem sheet_rel_of_isCurve {R : KAmb 2 → KAmb 2 → Prop} {P : 𝕄 → 𝕄 → Prop}
    (hP : ∀ a b c, P a b → P b c → P a c) (hRP : ∀ a b, R ((1 : ℝ), a) ((1 : ℝ), b) → P a b)
    {γ : ℝ → 𝕄} (h : sheetStructure.IsCurve R γ) : P (γ 0) (γ 1) := by
  have hwin : ∀ s ∈ Icc (0 : ℝ) 1, ∃ ε > 0, ∀ s₁ ∈ parWin s ε, ∀ s₂ ∈ parWin s ε, s₁ < s₂ →
      P (γ s₁) (γ s₂) := fun s hs => by
    obtain ⟨ε, hε, hw⟩ := sheet_window h hs
    exact ⟨ε, hε, fun s₁ h₁ s₂ h₂ h12 => hRP _ _ (hw s₁ h₁ s₂ h₂ h12)⟩
  choose! ε hε hw using hwin
  let c : Icc (0 : ℝ) 1 → Set ℝ := fun i => Ioo ((i : ℝ) - ε i) (i + ε i)
  have hcov : Icc (0 : ℝ) 1 ⊆ ⋃ i, c i := fun s hs =>
    mem_iUnion.2 ⟨⟨s, hs⟩, ⟨by linarith [hε s hs], by linarith [hε s hs]⟩⟩
  obtain ⟨n, hn, hsub⟩ := exists_subdivision c (fun _ => isOpen_Ioo) hcov
  have hT : TransGen P (γ 0) (γ 1) := transGen_of_subdivision γ hn fun k hk => by
    obtain ⟨i, hi⟩ := hsub k hk
    obtain ⟨ha, hab, hb⟩ := subdiv_bounds hn hk
    exact hw i i.2 _ ⟨hi ⟨le_rfl, hab.le⟩, ⟨ha, hab.le.trans hb⟩⟩ _
      ⟨hi ⟨hab.le, le_rfl⟩, ⟨ha.trans hab.le, hb⟩⟩ hab
  have key : ∀ a b, TransGen P a b → P a b := fun a b hab => by
    induction hab with
    | single h => exact h
    | tail _ h ih => exact hP _ _ _ ih h
  exact key _ _ hT

/-- **A causal curve of the sheet relates its ends in `minkowski 2`.** -/
theorem sheet_le_top_of_isCurve {γ : ℝ → 𝕄} (h : sheetStructure.IsCurve (KLe 0) γ) :
    (Causal.minkowski 2).le ⊤ (γ 0) (γ 1) :=
  sheet_rel_of_isCurve (P := fun a b => (Causal.minkowski 2).le ⊤ a b)
    (fun _ _ _ h₁ h₂ => (Causal.minkowski 2).le_trans h₁ h₂)
    (fun _ _ h => Causal.Flat.le_top_iff_minkQ.2 (kle_zero_one_iff.1 h)) h

/-- **A time-like curve of the sheet relates its ends chronologically in `minkowski 2`.** -/
theorem sheet_lt_top_of_isCurve {γ : ℝ → 𝕄} (h : sheetStructure.IsCurve (KLt 0) γ) :
    (Causal.minkowski 2).lt ⊤ (γ 0) (γ 1) :=
  sheet_rel_of_isCurve (P := fun a b => (Causal.minkowski 2).lt ⊤ a b)
    (fun _ _ _ h₁ h₂ => (Causal.minkowski 2).lt_trans h₁ h₂)
    (fun _ _ h => Causal.Flat.lt_top_iff_minkQ.2 (klt_zero_one_iff.1 h)) h

/-- **On a convex open set the causal relation of the sheet is the future cone.** -/
theorem sheetCausality_le_iff_of_convex {V : TopologicalSpace.Opens 𝕄}
    (hV : Convex ℝ (V : Set 𝕄)) {p q : 𝕄} :
    sheetCausality.le V p q ↔ p ∈ V ∧ q ∈ V ∧ (Causal.minkowski 2).le ⊤ p q := by
  constructor
  · intro h
    refine ⟨sheetCausality.le_mem_left h, sheetCausality.le_mem_right h, ?_⟩
    have key : ∀ a b, TransGen (CurveJoin (sheetStructure.IsCurve (KLe 0)) V) a b →
        (Causal.minkowski 2).le ⊤ a b := by
      intro a b hab
      induction hab with
      | single h =>
        obtain ⟨γ, hγ, -, rfl, rfl⟩ := h
        exact sheet_le_top_of_isCurve hγ
      | tail _ h ih =>
        obtain ⟨γ, hγ, -, rfl, rfl⟩ := h
        exact (Causal.minkowski 2).le_trans ih (sheet_le_top_of_isCurve hγ)
    exact key p q h
  · rintro ⟨hp, hq, h⟩
    have hc := Causal.Flat.le_top_iff_minkQ.1 h
    refine TransGen.single ⟨fun s => p + s • (q - p), sheet_isCurve_of
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      fun s₁ _ s₂ _ h12 => ?_, fun s hs => hV.add_smul_sub_mem hp hq hs, by simp, by simp⟩
    rw [kle_zero_one_iff]
    have e : p + s₂ • (q - p) - (p + s₁ • (q - p)) = (s₂ - s₁) • (q - p) := by module
    rw [e]
    exact isFutureCausal_smul_of_pos hc (by linarith)

/-- **On a convex open set the chronological relation of the sheet is the open future cone.** -/
theorem sheetCausality_lt_iff_of_convex {V : TopologicalSpace.Opens 𝕄}
    (hV : Convex ℝ (V : Set 𝕄)) {p q : 𝕄} :
    sheetCausality.lt V p q ↔ p ∈ V ∧ q ∈ V ∧ (Causal.minkowski 2).lt ⊤ p q := by
  constructor
  · intro h
    refine ⟨sheetCausality.lt_mem_left h, sheetCausality.lt_mem_right h, ?_⟩
    have key : ∀ a b, TransGen (CurveJoin (sheetStructure.IsCurve (KLt 0)) V) a b →
        (Causal.minkowski 2).lt ⊤ a b := by
      intro a b hab
      induction hab with
      | single h =>
        obtain ⟨γ, hγ, -, rfl, rfl⟩ := h
        exact sheet_lt_top_of_isCurve hγ
      | tail _ h ih =>
        obtain ⟨γ, hγ, -, rfl, rfl⟩ := h
        exact (Causal.minkowski 2).lt_trans ih (sheet_lt_top_of_isCurve hγ)
    exact key p q h
  · rintro ⟨hp, hq, h⟩
    have hc := Causal.Flat.lt_top_iff_minkQ.1 h
    refine TransGen.single ⟨fun s => p + s • (q - p), sheet_isCurve_of
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      fun s₁ _ s₂ _ h12 => ?_, fun s hs => hV.add_smul_sub_mem hp hq hs, by simp, by simp⟩
    rw [klt_zero_one_iff]
    have e : p + s₂ • (q - p) - (p + s₁ • (q - p)) = (s₂ - s₁) • (q - p) := by module
    rw [e]
    exact isFutureTimelike_smul (by linarith) hc

/-- **The flat comparison: the § 6 Causality of one sheet of `X_0` is lean-causal's Minkowski
causality** — both absolutely minimal on every open set, equal on the basis of convex open sets. -/
theorem sheetCausality_eq_minkowski : sheetCausality = Causal.minkowski 2 := by
  refine Causal.Causality.eq_of_agree_on_basis {O | Convex ℝ (O : Set 𝕄)} ?_
    (fun V => sheetStructure.precausality_absolutelyMinimalOn V)
    (fun V => Causal.minkowski_causallyArcConnected.absolutelyMinimalOn_all V) ?_
  · intro V x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 V.isOpen x hx
    exact ⟨⟨Metric.ball x r, Metric.isOpen_ball⟩, convex_ball x r, hball, Metric.mem_ball_self hr⟩
  · intro O hO x y
    exact ⟨(sheetCausality_le_iff_of_convex hO).trans (Causal.Flat.le_iff_of_convex hO).symm,
      (sheetCausality_lt_iff_of_convex hO).trans (Causal.Flat.lt_iff_of_convex hO).symm⟩

end Compare

/-! ## 5. The slice `t = 0` is a Cauchy surface -/

section Cauchy

/-- **The slice `t = 0` of the sheet is a Cauchy surface of its § 6 Causality** (ETT sense,
DEC-14: every inextensible causal curve meets it exactly once), by the comparison and
`Causal.Flat.isCauchySurface_graph_zero`. -/
theorem sheetCausality_isCauchySurface_slice :
    sheetCausality.IsCauchySurface {p : 𝕄 | p.1 = 0} := by
  rw [sheetCausality_eq_minkowski]
  exact Causal.Flat.isCauchySurface_graph_zero

/-- **The slice is acausal for FutPast's causal curves of the sheet**: a causal curve with both
ends at time `0` stays at its start. -/
theorem sheetStructure_isAcausal_slice : sheetStructure.IsAcausal {p : 𝕄 | p.1 = 0} := by
  intro γ hγ _ h0 h1 ⟨s, hs, hne⟩
  apply hne
  have hle : ∀ t ∈ Icc (0 : ℝ) 1, (Causal.minkowski 2).le ⊤ (γ 0) (γ t) := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst h; exact (Causal.minkowski 2).le_refl (by simp)
    · have := sheet_le_top_of_isCurve (hγ.comp_affine le_rfl h ht.2)
      simp only [mul_zero, add_zero, mul_one, sub_zero, zero_add] at this
      exact this
  have hge : ∀ t ∈ Icc (0 : ℝ) 1, (Causal.minkowski 2).le ⊤ (γ t) (γ 1) := by
    intro t ht
    rcases ht.2.eq_or_lt with h | h
    · subst h; exact (Causal.minkowski 2).le_refl (by simp)
    · have := sheet_le_top_of_isCurve (hγ.comp_affine ht.1 h le_rfl)
      simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at this
      exact this
  have h1' := Causal.minkowski_le_top_iff.1 (hle s hs)
  have h2' := Causal.minkowski_le_top_iff.1 (hge s hs)
  have n1 := norm_nonneg ((γ s).2 - (γ 0).2)
  have n2 := norm_nonneg ((γ 1).2 - (γ s).2)
  simp only [mem_setOf_eq] at h0 h1
  have ht : (γ s).1 = 0 := by linarith
  have hx : (γ s).2 - (γ 0).2 = 0 := norm_le_zero_iff.1 (by linarith)
  exact Prod.ext (by rw [ht, h0]) (sub_eq_zero.1 hx)

/-- **Instance**: the slice is non-empty. -/
theorem sheet_slice_nonempty : ({p : 𝕄 | p.1 = 0}).Nonempty := ⟨0, rfl⟩

/-- **Instance**: `(0, 0) ≪ (1, 0)` in the § 6 Causality of the sheet. -/
theorem sheetCausality_lt_instance : sheetCausality.lt ⊤ (0 : 𝕄) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) := by
  rw [sheetCausality_eq_minkowski, Causal.minkowski_lt_top_iff]
  simp

end Cauchy

end GX
