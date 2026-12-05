import GX.Lorentz.ParticleGHLocal

/-!
# BBS § 6.5, toward strong causality of the Cauchy class, model-free: a failure of strong causality at `y` is visible at the scale of every compact neighbourhood of `y` inside a locally strongly causal, causally closed open set, and escapes it through its frontier

Target `T-bbs-sc-escape` (`roadmap/roadmap.toml`, kind `research`; route
`papers/bbs/NOTES-3+1.md` N41 § 2, with N40; DEC-213, DEC-214, DEC-283, DEC-286). No ledger
label of its own, so nothing is marked. Imports the strict `GX.Lorentz.ParticleGHLocal` only
(lean-causal through it, DEC-33).

> Call an open `W` *good* if `closure {z | C.le W z.1 z.2} ∩ W ×ˢ W ⊆ {z | C.le W z.1 z.2}` (the
> unfolded `IsCausallyClosedOn W`) and `C.StronglyCausalOn W`. Let `C` be causally
> arc-connected. *(2a) The local criterion.* Let `W` be good, `N ⊆ W` and `y ∈ W`. Suppose some
> `V₀ ∈ 𝓝 y` has `J_M(a, b) ⊆ N` for all `a, b ∈ V₀`. Then strong causality holds at `y`.
> *(2b) The escape.* Assume `M` first countable, `W` good, `N ⊆ W` compact, `y ∈ int N`, and
> strong causality failing at `y`. […] `∂N` is compact, so a subsequence has `e_n → e`,
> `f_n → f` in `∂N`. Local closedness on `W` gives `y ≤_W e` and `f ≤_W y`, hence `y ≤ e` and
> `f ≤ y` with `e ≠ y ≠ f`, and `a_n ≤ e_n ≤ f_n ≤ b_n`. (N41 § 2, **[r]**)

The unfolded local causal closedness is lean-causal's scaffold `IsCausallyClosedOn`
(`scaffold/CausalScaffold/GerochEquiv.lean` l.108–110): « `def IsCausallyClosedOn (U : Opens M)
: Prop := closure {z : M × M | C.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆ {z : M × M |
C.le U z.1 z.2}` », which a strict lean-gx module may not import; it is stated here verbatim,
unfolded. So is `StronglyCausalOn W` (lean-causal `Causal/DiamondConfinement.lean` l.371–372, a
strict module not built at lean-gx's pin; identical to `GX.E0AbsMax.StronglyCausalOn`): « `∀ p ∈
W, ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ C.CausallyConvexIn V W` ». Strong causality *at* `y` is the body
of `Causal.Causality.StronglyCausal` at `p = y`: `∀ U ∈ 𝓝 y, ∃ V ∈ 𝓝 y, V ⊆ U ∧
C.CausallyConvexIn V ⊤`. Each unfolded form is its definition by `Iff.rfl`.

## Main declarations

* `GX.exists_first_mem_frontier`: a path, continuous on `[0, 1]`, from `int N` to a point outside
  `int N` has a first parameter `τ` on `∂N`, and the arc up to `τ` lies in `closure N` (pure
  topology: the infimum of the closed set of exit parameters).
* (a) `GX.stronglyCausalAt_of_forall_diamond_subset_opens` (diamonds of `V₀` inside `W` itself)
  and `GX.stronglyCausalAt_of_forall_diamond_subset` (inside `N ⊆ W`, the roadmap's form): with
  `C` causally arc-connected and `C.StronglyCausalOn W`, strong causality holds at `y`. Causal
  closedness of `W` is not used.
* (b) `GX.exists_escape_of_not_stronglyCausalAt` (`N` compact and closed) and
  `GX.exists_escape_of_not_stronglyCausalAt_of_t2` (`M` Hausdorff, `N` compact): sequences
  `a b e f : ℕ → M` and `e₀ f₀ ∈ frontier N` with `a → y`, `b → y`, `e → e₀`, `f → f₀`,
  `a n ≤ e n ≤ f n ≤ b n` in `M`, `a n ≤_W e n`, `f n ≤_W b n`, `y ≤_W e₀`, `f₀ ≤_W y` (hence in
  `M`), `e₀ ≠ y`, `f₀ ≠ y`.
* Instance `GX.staticCausality_escape_instance`: in the static model `ℝ × X` (any metric geodesic
  `X` with proper `ℝ × X`, e.g. `EuclideanSpace ℝ (Fin 1)`), at every point `p`, an open vertical
  diamond `W ∋ p` is good, a closed ball `N ⊆ W` is compact with `p ∈ int N`, the hypotheses of
  (a) hold, and (a)'s conclusion is obtained from it; `GX.staticCausality_escape_instance_fin1`
  specialises it to `EuclideanSpace ℝ (Fin 1)`.

## Hypothesis checklist

| the target (roadmap, N41 § 2) | here |
|---|---|
| (a) `C` causally arc-connected, `C.StronglyCausalOn W`, `N ⊆ W`, `y ∈ W`, `V₀ ∈ 𝓝 y`, `C.diamond ⊤ a b ⊆ N` | ✓ carried; ⚠ weakened: `W` causally closed is not used, and `N` may be `W` itself (`…_opens`) |
| (b) `M` first countable, `W` good, `N ⊆ W` compact, `y ∈ interior N`, failure at `y` | ⚠ strengthened: `N` closed added in the model-free form, `M` Hausdorff in the `T2Space` form (where `N` compact is closed); the form with neither is open |
| (b) conclusion: `a, b → y`, `e → e₀`, `f → f₀`, `e₀ f₀ ∈ frontier N`, the five relations, `y ≤ e₀`, `f₀ ≤ y` | ✓ all; generalised: `y ≤_W e₀`, `f₀ ≤_W y` (then `≤_M` by monotonicity), `e₀ ≠ y`, `f₀ ≠ y` |
| instance: static model at an open vertical diamond | ✓ `staticCausality_escape_instance`; the failure itself has no witness (disclosed) |

## SCOPE (disclosed)

* **(a) Closedness of `N`.** The model-free escape asks `IsClosed N` beside `IsCompact N`: the
  first exit point lies in `closure N`, and the arc up to it must lie in `W` for `a n ≤_W e n`.
  Without separation a compact set need not be closed; under `T2Space M` the hypothesis is
  discharged (`…_of_t2`). Whether the printed `N ⊆ W compact` suffices in a non-Hausdorff `M`
  is not settled here.
* **(b) The failure has no witness.** The hypotheses other than the failure hold in the static
  model, where strong causality holds everywhere; no space of the library is known to satisfy
  them together with a failure (N41's target block: the loop fan of
  `Causal/GHWithoutTarentin.lean` is not locally causally closed at its origin). The escape is a
  step of a proof by contradiction (N41 § 5), so an instance of all its hypotheses is not to be
  expected in a strongly causal model.
* **(c) Not here**: propagation of the failure to `f₀` and `e₀` (N41 § 3), the Cauchy step
  (§ 4, T-bbs-sc-cauchy-step), the local inputs in particle structures (§ 6,
  T-bbs-s6-particle-local-sc), the assembly (§ 5).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports.
-/

noncomputable section

open Set Filter Topology Metric

namespace GX

/-! ## 1. First exit through a frontier -/

section Topology

variable {M : Type*} [TopologicalSpace M]

/-- **First exit through the frontier**: a map `γ`, continuous on `[0, 1]`, with `γ 0 ∈ int N`
and `γ 1 ∉ int N`, has a parameter `τ ∈ [0, 1]` with `γ τ ∈ ∂N` and `γ t ∈ closure N` for every
`t ∈ [0, τ]`: `τ` is the infimum of the closed set of parameters outside `int N`. -/
theorem exists_first_mem_frontier {γ : ℝ → M} (hγ : ContinuousOn γ (Icc 0 1)) {N : Set M}
    (h0 : γ 0 ∈ interior N) (h1 : γ 1 ∉ interior N) :
    ∃ τ ∈ Icc (0 : ℝ) 1, γ τ ∈ frontier N ∧ ∀ t ∈ Icc (0 : ℝ) τ, γ t ∈ closure N := by
  set S : Set ℝ := Icc 0 1 ∩ γ ⁻¹' (interior N)ᶜ with hS
  have hScl : IsClosed S :=
    hγ.preimage_isClosed_of_isClosed isClosed_Icc isOpen_interior.isClosed_compl
  have h1S : (1 : ℝ) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, h1⟩
  have hSbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  have hτS : sInf S ∈ S := hScl.csInf_mem ⟨1, h1S⟩ hSbdd
  set τ := sInf S with hτ
  have hbefore : ∀ t ∈ Icc (0 : ℝ) 1, t < τ → γ t ∈ interior N := fun t ht htτ => by
    by_contra hn
    exact absurd (csInf_le hSbdd ⟨ht, hn⟩) (not_le.2 htτ)
  have hτpos : 0 < τ := by
    rcases hτS.1.1.eq_or_lt with h | h
    · exact absurd (h ▸ h0) hτS.2
    · exact h
  have hcl : γ τ ∈ closure N := by
    have hcw : ContinuousWithinAt γ (Ico 0 τ) τ :=
      (hγ τ hτS.1).mono fun t ht => ⟨ht.1, ht.2.le.trans hτS.1.2⟩
    have hmem : τ ∈ closure (Ico (0 : ℝ) τ) := by
      rw [closure_Ico hτpos.ne]; exact ⟨hτpos.le, le_rfl⟩
    refine closure_mono ?_ (hcw.mem_closure_image hmem)
    rintro _ ⟨t, ht, rfl⟩
    exact interior_subset (hbefore t ⟨ht.1, ht.2.le.trans hτS.1.2⟩ ht.2)
  refine ⟨τ, hτS.1, ⟨hcl, hτS.2⟩, fun t ht => ?_⟩
  rcases ht.2.lt_or_eq with h | h
  · exact subset_closure (interior_subset (hbefore t ⟨ht.1, ht.2.trans hτS.1.2⟩ h))
  · exact h ▸ hcl

end Topology

/-! ## 2. The local criterion and the escape -/

section Escape

variable {M : Type*} [TopologicalSpace M] {C : Causal.Causality M}

/-- **(2a), with the diamonds inside `W`**: if `C` is causally arc-connected and strongly causal
on the open `W ∋ y`, and the diamonds `J_M(a, b)` of the points of some `V₀ ∈ 𝓝 y` lie in `W`,
strong causality holds at `y`: the curves between points of `V₀` stay in `W`. -/
theorem stronglyCausalAt_of_forall_diamond_subset_opens (hC : C.CausallyArcConnected)
    {W : TopologicalSpace.Opens M}
    (hW : ∀ p ∈ W, ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ C.CausallyConvexIn V W) {y : M} (hy : y ∈ W)
    {V₀ : Set M} (hV₀ : V₀ ∈ 𝓝 y) (hdiam : ∀ a ∈ V₀, ∀ b ∈ V₀, C.diamond ⊤ a b ⊆ W) :
    ∀ U ∈ 𝓝 y, ∃ V ∈ 𝓝 y, V ⊆ U ∧ C.CausallyConvexIn V ⊤ := by
  intro U hU
  obtain ⟨V, hV, hVU, hVc⟩ := hW y hy (U ∩ V₀) (inter_mem hU hV₀)
  refine ⟨V, hV, hVU.trans inter_subset_left, fun _ _ => trivial, fun p hp q hq u hu => ?_⟩
  have hpV₀ : p ∈ V₀ := (hVU hp).2
  have hqV₀ : q ∈ V₀ := (hVU hq).2
  obtain ⟨hpu, huq⟩ := Causal.Causality.mem_diamond.1 hu
  -- a causal curve between two points of `J_M(p, q)` stays in `J_M(p, q) ⊆ W`
  have key : ∀ x z, C.le ⊤ p x → C.le ⊤ x z → C.le ⊤ z q → C.le W x z := by
    intro x z hpx hxz hzq
    obtain ⟨γ, hγ, rfl, rfl⟩ := (hC ⊤ le_rfl x z).1.1 hxz
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ W := fun t ht =>
      hdiam p hpV₀ q hqV₀ (Causal.Causality.mem_diamond.2
        ⟨C.le_trans hpx (hγ.le_of_le le_rfl ht.1 ht.2),
          C.le_trans (hγ.le_of_le ht.1 ht.2 le_rfl) hzq⟩)
    have hγW : C.CausalCurveOn W γ 0 1 := Causal.CurveOn.restrict hγ le_rfl le_rfl le_top hmem
    exact hγW.le_of_le le_rfl zero_le_one le_rfl
  have hutop : u ∈ (⊤ : TopologicalSpace.Opens M) := trivial
  have hqtop : q ∈ (⊤ : TopologicalSpace.Opens M) := trivial
  exact hVc.2 p hp q hq (Causal.Causality.mem_diamond.2
    ⟨key p u (C.le_refl (C.le_mem_left hpu)) hpu huq, key u q hpu huq (C.le_refl hqtop)⟩)

/-- **(2a), the local criterion** (N41 § 2): `C` causally arc-connected, `C.StronglyCausalOn W`,
`N ⊆ W`, `y ∈ W`, and `J_M(a, b) ⊆ N` for all `a, b` in some `V₀ ∈ 𝓝 y`; then strong causality
holds at `y`. -/
theorem stronglyCausalAt_of_forall_diamond_subset (hC : C.CausallyArcConnected)
    {W : TopologicalSpace.Opens M}
    (hW : ∀ p ∈ W, ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ C.CausallyConvexIn V W) {N : Set M} (hNW : N ⊆ W)
    {y : M} (hy : y ∈ W) {V₀ : Set M} (hV₀ : V₀ ∈ 𝓝 y)
    (hdiam : ∀ a ∈ V₀, ∀ b ∈ V₀, C.diamond ⊤ a b ⊆ N) :
    ∀ U ∈ 𝓝 y, ∃ V ∈ 𝓝 y, V ⊆ U ∧ C.CausallyConvexIn V ⊤ :=
  stronglyCausalAt_of_forall_diamond_subset_opens hC hW hy hV₀
    fun a ha b hb => (hdiam a ha b hb).trans hNW

/-- **(2b), the escape** (N41 § 2), model-free: `M` first countable, `C` causally
arc-connected, `W` open with `≤_W` closed in `W × W` and `C.StronglyCausalOn W`, `N ⊆ W`
compact and closed, `y ∈ int N`, strong causality failing at `y`. Then there are `a, b → y`,
`e → e₀`, `f → f₀` with `e₀, f₀ ∈ ∂N`, `a n ≤ e n ≤ f n ≤ b n`, `a n ≤_W e n`, `f n ≤_W b n`,
`y ≤_W e₀`, `f₀ ≤_W y`, `y ≤ e₀`, `f₀ ≤ y`, `e₀ ≠ y` and `f₀ ≠ y`. -/
theorem exists_escape_of_not_stronglyCausalAt [FirstCountableTopology M]
    (hC : C.CausallyArcConnected) {W : TopologicalSpace.Opens M}
    (hWc : closure {z : M × M | C.le W z.1 z.2} ∩ ((W : Set M) ×ˢ (W : Set M)) ⊆
      {z : M × M | C.le W z.1 z.2})
    (hW : ∀ p ∈ W, ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ C.CausallyConvexIn V W)
    {N : Set M} (hNc : IsCompact N) (hNcl : IsClosed N)
    (hNW : N ⊆ W) {y : M} (hy : y ∈ interior N)
    (hfail : ¬ ∀ U ∈ 𝓝 y, ∃ V ∈ 𝓝 y, V ⊆ U ∧ C.CausallyConvexIn V ⊤) :
    ∃ a b e f : ℕ → M, ∃ e₀ ∈ frontier N, ∃ f₀ ∈ frontier N,
      Tendsto a atTop (𝓝 y) ∧ Tendsto b atTop (𝓝 y) ∧
      Tendsto e atTop (𝓝 e₀) ∧ Tendsto f atTop (𝓝 f₀) ∧
      (∀ n, C.le ⊤ (a n) (e n) ∧ C.le ⊤ (e n) (f n) ∧ C.le ⊤ (f n) (b n) ∧
        C.le W (a n) (e n) ∧ C.le W (f n) (b n)) ∧
      C.le W y e₀ ∧ C.le W f₀ y ∧ C.le ⊤ y e₀ ∧ C.le ⊤ f₀ y ∧ e₀ ≠ y ∧ f₀ ≠ y := by
  have hyW : y ∈ W := hNW (interior_subset hy)
  have hfrW : ∀ {x}, x ∈ frontier N → x ∈ W := fun hx =>
    hNW (hNcl.closure_subset (frontier_subset_closure hx))
  -- (2a): the failure is witnessed by a diamond leaving `N`, at every scale
  have hesc : ∀ V₀ ∈ 𝓝 y, ∃ a ∈ V₀, ∃ b ∈ V₀, ∃ c, C.le ⊤ a c ∧ C.le ⊤ c b ∧ c ∉ N := by
    intro V₀ hV₀
    by_contra hno
    push Not at hno
    exact hfail (stronglyCausalAt_of_forall_diamond_subset hC hW hNW hyW hV₀
      fun a ha b hb c hc => hno a ha b hb c (Causal.Causality.mem_diamond.1 hc).1
        (Causal.Causality.mem_diamond.1 hc).2)
  obtain ⟨B, hB⟩ := (𝓝 y).exists_antitone_basis
  have hBN : ∀ n, B n ∩ interior N ∈ 𝓝 y := fun n =>
    inter_mem (hB.mem n) (isOpen_interior.mem_nhds hy)
  choose a ha b hb c hac hcb hcN using fun n => hesc _ (hBN n)
  -- the first exit `e n` on a curve from `a n` to `c n`
  have hexit : ∀ n, ∃ e, e ∈ frontier N ∧ C.le ⊤ (a n) e ∧ C.le W (a n) e ∧ C.le ⊤ e (c n) := by
    intro n
    obtain ⟨γ, hγ, hγ0, hγ1⟩ := (hC ⊤ le_rfl (a n) (c n)).1.1 (hac n)
    have hcont := Causal.CurveOn.continuousOn C.isRelFamily_le hγ
    obtain ⟨τ, hτ, hfr, hcl⟩ := exists_first_mem_frontier hcont
      (by rw [hγ0]; exact (ha n).2) (by rw [hγ1]; exact fun h => hcN n (interior_subset h))
    have hγW : C.CausalCurveOn W γ 0 τ := Causal.CurveOn.restrict hγ le_rfl hτ.2 le_top
      fun t ht => hNW (hNcl.closure_subset (hcl t ht))
    refine ⟨γ τ, hfr, ?_, ?_, ?_⟩
    · rw [← hγ0]; exact hγ.le_of_le le_rfl hτ.1 hτ.2
    · rw [← hγ0]; exact hγW.le_of_le le_rfl hτ.1 le_rfl
    · rw [← hγ1]; exact hγ.le_of_le hτ.1 hτ.2 le_rfl
  -- the last re-entry `f n` on a curve from `c n` to `b n`
  have hentry : ∀ n, ∃ f, f ∈ frontier N ∧ C.le ⊤ f (b n) ∧ C.le W f (b n) ∧ C.le ⊤ (c n) f := by
    intro n
    obtain ⟨γ, hγ, hγ0, hγ1⟩ := (hC ⊤ le_rfl (c n) (b n)).1.1 (hcb n)
    have hcont := Causal.CurveOn.continuousOn C.isRelFamily_le hγ
    have hδ : ContinuousOn (fun t => γ (1 - t)) (Icc 0 1) :=
      hcont.comp (continuous_const.sub continuous_id).continuousOn
        fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨τ, hτ, hfr, hcl⟩ := exists_first_mem_frontier hδ
      (by simp only [sub_zero]; rw [hγ1]; exact (hb n).2)
      (by simp only [sub_self]; rw [hγ0]; exact fun h => hcN n (interior_subset h))
    have hσ0 : (0 : ℝ) ≤ 1 - τ := by linarith [hτ.2]
    have hσ1 : 1 - τ ≤ 1 := by linarith [hτ.1]
    have hγW : C.CausalCurveOn W γ (1 - τ) 1 := Causal.CurveOn.restrict hγ hσ0 le_rfl le_top
      fun t ht => by
        have := hcl (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        rw [sub_sub_cancel] at this
        exact hNW (hNcl.closure_subset this)
    refine ⟨γ (1 - τ), hfr, ?_, ?_, ?_⟩
    · rw [← hγ1]; exact hγ.le_of_le hσ0 hσ1 le_rfl
    · rw [← hγ1]; exact hγW.le_of_le le_rfl hσ1 le_rfl
    · rw [← hγ0]; exact hγ.le_of_le le_rfl hσ0 hσ1
  choose e he hae haeW hec using hexit
  choose f hf hfb hfbW hcf using hentry
  -- subsequences in the compact `N`
  have heN : ∀ n, e n ∈ N := fun n => hNcl.closure_subset (frontier_subset_closure (he n))
  have hfN : ∀ n, f n ∈ N := fun n => hNcl.closure_subset (frontier_subset_closure (hf n))
  obtain ⟨e₀, -, φ, hφ, he₀⟩ := hNc.tendsto_subseq heN
  obtain ⟨f₀, -, ψ, hψ, hf₀⟩ := hNc.tendsto_subseq fun n => hfN (φ n)
  have hθ : StrictMono (φ ∘ ψ) := hφ.comp hψ
  have ha' : Tendsto (a ∘ (φ ∘ ψ)) atTop (𝓝 y) :=
    (hB.tendsto fun n => (ha n).1).comp hθ.tendsto_atTop
  have hb' : Tendsto (b ∘ (φ ∘ ψ)) atTop (𝓝 y) :=
    (hB.tendsto fun n => (hb n).1).comp hθ.tendsto_atTop
  have he' : Tendsto (e ∘ (φ ∘ ψ)) atTop (𝓝 e₀) := he₀.comp hψ.tendsto_atTop
  have hf' : Tendsto (f ∘ (φ ∘ ψ)) atTop (𝓝 f₀) := hf₀
  have he₀fr : e₀ ∈ frontier N :=
    isClosed_frontier.mem_of_tendsto he' (Eventually.of_forall fun n => he _)
  have hf₀fr : f₀ ∈ frontier N :=
    isClosed_frontier.mem_of_tendsto hf' (Eventually.of_forall fun n => hf _)
  -- local causal closedness on `W`
  have hye : C.le W y e₀ := by
    have hcl : (y, e₀) ∈ closure {z : M × M | C.le W z.1 z.2} :=
      mem_closure_of_tendsto (ha'.prodMk_nhds he')
        (Eventually.of_forall fun n => haeW ((φ ∘ ψ) n))
    exact hWc ⟨hcl, hyW, hfrW he₀fr⟩
  have hfy : C.le W f₀ y := by
    have hcl : (f₀, y) ∈ closure {z : M × M | C.le W z.1 z.2} :=
      mem_closure_of_tendsto (hf'.prodMk_nhds hb')
        (Eventually.of_forall fun n => hfbW ((φ ∘ ψ) n))
    exact hWc ⟨hcl, hfrW hf₀fr, hyW⟩
  refine ⟨a ∘ (φ ∘ ψ), b ∘ (φ ∘ ψ), e ∘ (φ ∘ ψ), f ∘ (φ ∘ ψ), e₀, he₀fr, f₀, hf₀fr,
    ha', hb', he', hf', fun n => ⟨hae _, C.le_trans (hec _) (hcf _), hfb _, haeW _, hfbW _⟩,
    hye, hfy, C.le_mono le_top hye, C.le_mono le_top hfy, ?_, ?_⟩
  · rintro rfl; exact he₀fr.2 hy
  · rintro rfl; exact hf₀fr.2 hy

/-- **(2b), the escape, Hausdorff form**: as `exists_escape_of_not_stronglyCausalAt`, with
`M` Hausdorff (added to the roadmap's statement) and `N ⊆ W` compact. -/
theorem exists_escape_of_not_stronglyCausalAt_of_t2 [FirstCountableTopology M] [T2Space M]
    (hC : C.CausallyArcConnected) {W : TopologicalSpace.Opens M}
    (hWc : closure {z : M × M | C.le W z.1 z.2} ∩ ((W : Set M) ×ˢ (W : Set M)) ⊆
      {z : M × M | C.le W z.1 z.2})
    (hW : ∀ p ∈ W, ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ C.CausallyConvexIn V W)
    {N : Set M} (hNc : IsCompact N)
    (hNW : N ⊆ W) {y : M} (hy : y ∈ interior N)
    (hfail : ¬ ∀ U ∈ 𝓝 y, ∃ V ∈ 𝓝 y, V ⊆ U ∧ C.CausallyConvexIn V ⊤) :
    ∃ a b e f : ℕ → M, ∃ e₀ ∈ frontier N, ∃ f₀ ∈ frontier N,
      Tendsto a atTop (𝓝 y) ∧ Tendsto b atTop (𝓝 y) ∧
      Tendsto e atTop (𝓝 e₀) ∧ Tendsto f atTop (𝓝 f₀) ∧
      (∀ n, C.le ⊤ (a n) (e n) ∧ C.le ⊤ (e n) (f n) ∧ C.le ⊤ (f n) (b n) ∧
        C.le W (a n) (e n) ∧ C.le W (f n) (b n)) ∧
      C.le W y e₀ ∧ C.le W f₀ y ∧ C.le ⊤ y e₀ ∧ C.le ⊤ f₀ y ∧ e₀ ≠ y ∧ f₀ ≠ y :=
  exists_escape_of_not_stronglyCausalAt hC hWc hW hNc hNc.isClosed hNW hy hfail

end Escape

/-! ## 3. Instance: the static model -/

section Instance

variable {X : Type*} [MetricSpace X] [Causal.GeodesicSpace X] [ProperSpace X]

/-- **Instance of the hypotheses of (a) and of (b) other than the failure**: in the static model
`ℝ × X` (`X` a proper metric geodesic space), at every point `p`, an open vertical diamond
`W ∋ p` (`staticCausality_causallyClosedNear`) has `≤_W` closed in `W × W` and is strongly causal
as a spacetime; the static causality is causally arc-connected; a closed ball `N ⊆ W` around `p`
is compact and closed with `p ∈ int N`; some `V₀ ∈ 𝓝 p` has its diamonds inside `N`; and (a)'s
conclusion, strong causality at `p`, is obtained from `stronglyCausalAt_of_forall_diamond_subset`
with these. -/
theorem staticCausality_escape_instance (p : ℝ × X) :
    ∃ W : TopologicalSpace.Opens (ℝ × X), p ∈ W ∧
      closure {z : (ℝ × X) × (ℝ × X) | (Causal.staticCausality X).le W z.1 z.2} ∩
          ((W : Set (ℝ × X)) ×ˢ (W : Set (ℝ × X))) ⊆
        {z : (ℝ × X) × (ℝ × X) | (Causal.staticCausality X).le W z.1 z.2} ∧
      (∀ q ∈ W, ∀ U ∈ 𝓝 q, ∃ V ∈ 𝓝 q, V ⊆ U ∧ (Causal.staticCausality X).CausallyConvexIn V W) ∧
      (Causal.staticCausality X).CausallyArcConnected ∧
      ∃ N : Set (ℝ × X), IsCompact N ∧ IsClosed N ∧ N ⊆ W ∧ p ∈ interior N ∧
        ∃ V₀ ∈ 𝓝 p, (∀ a ∈ V₀, ∀ b ∈ V₀, (Causal.staticCausality X).diamond ⊤ a b ⊆ N) ∧
          ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ (Causal.staticCausality X).CausallyConvexIn V ⊤ := by
  obtain ⟨W, hpW, -, hWc⟩ := staticCausality_causallyClosedNear p univ univ_mem
  have hSC : ∀ q ∈ W, ∀ U ∈ 𝓝 q, ∃ V ∈ 𝓝 q, V ⊆ U ∧
      (Causal.staticCausality X).CausallyConvexIn V W := by
    intro q hq U hU
    obtain ⟨V, hV, hVU, hVc⟩ := Causal.staticCausality.stronglyCausal q (U ∩ W)
      (inter_mem hU (W.isOpen.mem_nhds hq))
    refine ⟨V, hV, hVU.trans inter_subset_left, fun x hx => (hVU hx).2,
      fun a ha b hb z hz => hVc.2 a ha b hb ?_⟩
    obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hz
    exact Causal.Causality.mem_diamond.2
      ⟨(Causal.staticCausality X).le_mono le_top h1, (Causal.staticCausality X).le_mono le_top h2⟩
  have hC : (Causal.staticCausality X).CausallyArcConnected :=
    Causal.staticCausality.causallyArcConnected
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (W.isOpen.mem_nhds hpW)
  have hNW : closedBall p (ε / 2) ⊆ W :=
    (closedBall_subset_ball (half_lt_self hε)).trans hball
  have hpN : p ∈ interior (closedBall p (ε / 2)) :=
    mem_interior.2 ⟨ball p (ε / 2), ball_subset_closedBall, isOpen_ball,
      mem_ball_self (half_pos hε)⟩
  obtain ⟨V₀, hV₀, hV₀N, hV₀c⟩ := Causal.staticCausality.stronglyCausal p
    (closedBall p (ε / 2)) (mem_interior_iff_mem_nhds.1 hpN)
  have hdiam : ∀ a ∈ V₀, ∀ b ∈ V₀,
      (Causal.staticCausality X).diamond ⊤ a b ⊆ closedBall p (ε / 2) :=
    fun a ha b hb => (hV₀c.2 a ha b hb).trans hV₀N
  exact ⟨W, hpW, hWc, hSC, hC, closedBall p (ε / 2), isCompact_closedBall p _,
    isClosed_closedBall, hNW, hpN, V₀, hV₀, hdiam,
    stronglyCausalAt_of_forall_diamond_subset hC hSC hNW hpW hV₀ hdiam⟩

/-- The instance at `X = EuclideanSpace ℝ (Fin 1)`, as the roadmap names it. -/
theorem staticCausality_escape_instance_fin1 (p : ℝ × EuclideanSpace ℝ (Fin 1)) :
    ∃ W : TopologicalSpace.Opens (ℝ × EuclideanSpace ℝ (Fin 1)), p ∈ W ∧
      closure {z | (Causal.staticCausality (EuclideanSpace ℝ (Fin 1))).le W z.1 z.2} ∩
          ((W : Set _) ×ˢ (W : Set _)) ⊆
        {z | (Causal.staticCausality (EuclideanSpace ℝ (Fin 1))).le W z.1 z.2} ∧
      (∀ q ∈ W, ∀ U ∈ 𝓝 q, ∃ V ∈ 𝓝 q, V ⊆ U ∧
        (Causal.staticCausality (EuclideanSpace ℝ (Fin 1))).CausallyConvexIn V W) ∧
      (Causal.staticCausality (EuclideanSpace ℝ (Fin 1))).CausallyArcConnected ∧
      ∃ N : Set (ℝ × EuclideanSpace ℝ (Fin 1)), IsCompact N ∧ IsClosed N ∧ N ⊆ W ∧
        p ∈ interior N ∧ ∃ V₀ ∈ 𝓝 p,
          (∀ a ∈ V₀, ∀ b ∈ V₀,
            (Causal.staticCausality (EuclideanSpace ℝ (Fin 1))).diamond ⊤ a b ⊆ N) ∧
          ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧
            (Causal.staticCausality (EuclideanSpace ℝ (Fin 1))).CausallyConvexIn V ⊤ :=
  staticCausality_escape_instance p

end Instance

end GX
