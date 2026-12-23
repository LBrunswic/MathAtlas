import Lorentz.ExtendIsometry.Local
import Lorentz.ExtendIsometry.Jets
import Causal.CBG.Corresponding

/-!
# The extension of an isometry to `U ∪ C`, for a causally convex `U`

Target T-loc-vacuum-rigid-germ (`programme/roadmap.toml`; layer 3). No label is marked: `Main.lean` has the
lemma, in the setting of the paper.

`U ⊆ N` open, `ψ` an injective morphism on `U`, `U` and `ψ(U)` causally convex, `N` and `M` globally hyperbolic.
`C = Causal.CBG.correspondingSet U ψ`.

* `TimeOrientation.IsMorOn.isCorrPair`: `ψ` matches `≤` and `≪` of the two spacetimes on `U`.
* `exists_extension`: the local extension at a point with a chronological past or future in `U`.
* `tendsto_of_corresponds`: **`ψ` has a limit along `U` at every such point**, the corresponding point. Prop 3.7
  (ii) has it along the timelike curves.
* `exists_extension_correspondingSet`: `C` is open in `∂U`; `ψ` extends to `Ψ`, injective and C^m on `U ∪ C`, the
  restriction of a C^m diffeomorphism `φ` near each point, and `φ^* g' = g` with derivatives on `closure U`.
* `Causal.CBG.Corresponds.eq_of_tendsto`: a limit along `U` is the only corresponding point.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `U` a CGHD | ⚠ replaced by causal convexity and `hside`; `Main.lean` derives them |
| smooth | ⚠ weakened: C^n metrics, `m + 1 ≤ n`; `ψ` C^l, `l ≥ 2`, `l ≥ m` |

## SCOPE (disclosed)

* « Smooth on `U ∪ C` » is read as: near each point, the restriction of a smooth map of an open set. `∂U` is not
  smooth in general, so `U ∪ C` is not a manifold with boundary.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

/-- If `ψ` has a limit at `z` along `U`, the limit is the only point corresponding to `z`. -/
theorem Causal.CBG.Corresponds.eq_of_tendsto {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {U : Set X} {ψ : X → Y} {z : X} {a b : Y} (hc : Causal.CBG.Corresponds U ψ z b)
    (h : Tendsto ψ (𝓝[U] z) (𝓝 a)) : b = a := by
  haveI : NeBot (𝓝[U] z) :=
    mem_closure_iff_nhdsWithin_neBot.1 (Causal.CBG.mem_closure_of_corresponds hc)
  exact eq_of_nhds_neBot
    (ClusterPt.mono (Causal.CBG.corresponds_iff_mapClusterPt.1 hc : ClusterPt b (map ψ (𝓝[U] z))) h)

namespace Lorentz

universe u u' v v'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]

namespace TimeOrientation

variable {gN : Metric E N} {gM : Metric E' M} {τN : TimeOrientation gN} {τM : TimeOrientation gM}
  {l : ℕ∞ω} {U : Opens N} {ψ : N → M}

section Pair

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [Nonempty N]
  (hdim : Module.finrank ℝ E = Module.finrank ℝ E')
include hdim

/-- **An injective morphism on a causally convex open set with a causally convex image is a pair of
`Causal.CBG.IsCorrPair`**: `ψ` matches `≤`, `≪` of the spacetimes on `U`. `V` is the open image. -/
theorem IsMorOn.isCorrPair (hψ : τN.IsMorOn τM l U ψ) (hl : l ≠ 0) (hinj : InjOn ψ U) {V : Opens M}
    (hVU : (V : Set M) = ψ '' U) (hU : τN.causality.CausallyConvexIn (U : Set N) ⊤)
    (hV : τM.causality.CausallyConvexIn (V : Set M) ⊤) :
    Causal.CBG.IsCorrPair τN.causality τM.causality U V ψ (invFunOn ψ U) := by
  have hψ1 : τN.IsMorOn τM 1 U ψ := hψ.of_le (ENat.one_le_iff_ne_zero_withTop.2 hl)
  have hE := hψ1.isEMorphismOn hdim one_ne_zero
  have hV' : V = hE.imageOpens U le_rfl := Opens.ext hVU
  have hE' := (hψ1.inv hdim one_ne_zero hinj).isEMorphismOn hdim.symm one_ne_zero
  rw [← hV'] at hE'
  have hA := τN.causality_causallyArcConnected
  have hA' := τM.causality_causallyArcConnected
  have hl' := hinj.leftInvOn_invFunOn
  have hmaps : MapsTo ψ U V := fun z hz ↦ by
    have h : ψ z ∈ (V : Set M) := by rw [hVU]; exact mem_image_of_mem ψ hz
    exact h
  have hV'' : ∀ y ∈ V, y ∈ ψ '' U := fun y hy ↦ by rw [← hVU]; exact hy
  refine
    { mapsTo := hmaps
      mapsTo_inv := fun y hy ↦ invFunOn_mem (hV'' y hy)
      leftInvOn := hl'
      rightInvOn := fun y hy ↦ invFunOn_eq (hV'' y hy)
      continuousOn := hE.continuousOn
      continuousOn_inv := hE'.continuousOn
      le_iff := fun x hx y hy ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩
      lt_iff := fun x hx y hy ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩ }
  · exact τM.causality.le_mono le_top (hE.map_le U V le_rfl hmaps
      (Causal.Causality.le_of_causallyConvexIn_of_le hA hU subset_rfl le_top hx hy hxy))
  · have h1 := Causal.Causality.le_of_causallyConvexIn_of_le hA' hV subset_rfl le_top (hmaps hx)
      (hmaps hy) hxy
    have := hE'.map_le V ⊤ le_rfl (fun _ _ ↦ trivial) h1
    rwa [hl' hx, hl' hy] at this
  · exact τM.causality.lt_mono le_top (hE.map_lt U V le_rfl hmaps
      (Causal.Causality.lt_of_causallyConvexIn hA hU hx hy hxy))
  · have h1 := Causal.Causality.lt_of_causallyConvexIn hA' hV (hmaps hx) (hmaps hy) hxy
    have := hE'.map_lt V ⊤ le_rfl (fun _ _ ↦ trivial) h1
    rwa [hl' hx, hl' hy] at this

end Pair

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [T2Space N] [T2Space M]
  (hdim : Module.finrank ℝ E = Module.finrank ℝ E')
  {m : ℕ∞} (hm : m ≠ 0) {n k : ℕ∞ω} (hmn : (m : ℕ∞ω) + 1 ≤ n) (hk : n + 1 ≤ k)
  [IsManifold 𝓘(ℝ, E) k N] [IsManifold 𝓘(ℝ, E') k M] (hgN : gN.IsCkMetric n)
  (hgM : gM.IsCkMetric n) (hl : 2 ≤ l) (hψ : τN.IsMorOn τM l U ψ) {V : Opens M} {s : M → N}
  (hcorr : Causal.CBG.IsCorrPair τN.causality τM.causality U V ψ s)
  (hGN : τN.causality.GloballyHyperbolic) (hGM : τM.causality.GloballyHyperbolic)
  (hU : τN.causality.CausallyConvexIn (U : Set N) ⊤)
  (hV : τM.causality.CausallyConvexIn (V : Set M) ⊤) {p : N} {q : M}
include hdim hm hmn hk hgN hgM hl hψ hcorr hGN hGM hU hV

/-- **The local extension, on both sides**: `exists_extension_of_lt` and its time reversal. -/
theorem exists_extension (hc : Causal.CBG.Corresponds (U : Set N) ψ p q)
    (hside : ∃ y ∈ U, τN.causality.lt ⊤ y p ∨ τN.causality.lt ⊤ p y) :
    ∃ φ : OpenPartialHomeomorph N M, p ∈ φ.source ∧ φ p = q ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') m φ φ.source ∧ ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, E) m φ.symm φ.target ∧
      EqOn φ ψ (φ.source ∩ U) ∧
      ∃ x₀ ∈ U, ∀ z ∈ φ.source, ∃ v : TangentSpace 𝓘(ℝ, E) x₀,
        (⟨x₀, v⟩ : TangentBundle 𝓘(ℝ, E) N) ∈ gN.expDomain ∧ gN.exp ⟨x₀, v⟩ = z ∧
        (⟨ψ x₀, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ x₀ v⟩ : TangentBundle 𝓘(ℝ, E') M) ∈ gM.expDomain ∧
        φ z = gM.exp ⟨ψ x₀, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ x₀ v⟩ := by
  have hp := Causal.CBG.mem_closure_of_corresponds hc
  obtain ⟨y, hy, h1 | h1⟩ := hside
  · exact exists_extension_of_lt hdim hm hmn hk hgN hgM hl hψ hcorr hGN hGM hU hV hp hc hy h1
  · refine exists_extension_of_lt (τN := τN.reverse) (τM := τM.reverse) (V := V) (s := s) hdim hm hmn
      hk hgN hgM hl hψ.reverse ?_ ?_ ?_ ?_ ?_ hp hc hy ?_
    · rw [reverse_causality, reverse_causality]; exact hcorr.dual
    · rw [reverse_causality]; exact Causal.Causality.dual_globallyHyperbolic.2 hGN
    · rw [reverse_causality]; exact Causal.Causality.dual_globallyHyperbolic.2 hGM
    · rw [reverse_causality]; exact Causal.Causality.dual_causallyConvexIn.2 hU
    · rw [reverse_causality]; exact Causal.Causality.dual_causallyConvexIn.2 hV
    · rw [reverse_causality]; exact h1

/-- **`ψ` has a limit along `U` at a point with a corresponding point**: the corresponding point. -/
theorem tendsto_of_corresponds (hc : Causal.CBG.Corresponds (U : Set N) ψ p q)
    (hside : ∃ y ∈ U, τN.causality.lt ⊤ y p ∨ τN.causality.lt ⊤ p y) :
    Tendsto ψ (𝓝[U] p) (𝓝 q) := by
  obtain ⟨φ, hp, hq, -, -, heq, -⟩ := exists_extension hdim hm hmn hk hgN hgM hl hψ hcorr hGN hGM hU
    hV hc hside
  rw [← hq]
  refine ((φ.continuousAt hp).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [inter_mem_nhdsWithin (U : Set N) (φ.open_source.mem_nhds hp)] with x hx
  exact heq ⟨hx.2, hx.1⟩

omit hU hV hcorr in
/-- **Sbierski's Lemma 3.8, for causally convex `U` and `ψ(U)`.** `C` is `Causal.CBG.correspondingSet`,
the points of `∂U` with a corresponding point. -/
theorem exists_extension_correspondingSet (hml : (m : ℕ∞ω) ≤ l) (hinj : InjOn ψ U)
    (hVU : (V : Set M) = ψ '' U) (hU : τN.causality.CausallyConvexIn (U : Set N) ⊤)
    (hV : τM.causality.CausallyConvexIn (V : Set M) ⊤)
    (hside : ∀ p ∈ frontier (U : Set N), ∃ y ∈ U, τN.causality.lt ⊤ y p ∨ τN.causality.lt ⊤ p y) :
    (∃ O : Opens N, Causal.CBG.correspondingSet (U : Set N) ψ = (O : Set N) ∩ frontier (U : Set N)) ∧
    ∃ Ψ : N → M, EqOn Ψ ψ U ∧
      (∀ p ∈ Causal.CBG.correspondingSet (U : Set N) ψ, Ψ p ∈ frontier (ψ '' U) ∧
        Causal.CBG.Corresponds (U : Set N) ψ p (Ψ p)) ∧
      InjOn Ψ (U ∪ Causal.CBG.correspondingSet (U : Set N) ψ) ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') m Ψ (U ∪ Causal.CBG.correspondingSet (U : Set N) ψ) ∧
      ∀ p ∈ (U : Set N) ∪ Causal.CBG.correspondingSet (U : Set N) ψ,
        ∃ φ : OpenPartialHomeomorph N M, p ∈ φ.source ∧
          ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') m φ φ.source ∧
          ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, E) m φ.symm φ.target ∧
          EqOn φ Ψ (φ.source ∩ (U ∪ Causal.CBG.correspondingSet (U : Set N) ψ)) ∧
          φ.source ∩ frontier (U : Set N) ⊆ Causal.CBG.correspondingSet (U : Set N) ψ ∧
          ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k N, ∀ x ∈ φ.source ∩ closure (U : Set N),
            x ∈ e.source → ∀ i : ℕ, (i : ℕ∞ω) + 1 ≤ m →
              iteratedFDeriv ℝ i (gM.pullCoordIn φ e) (e x) =
                iteratedFDeriv ℝ i (gN.coordIn e) (e x) := by
  classical
  set C := Causal.CBG.correspondingSet (U : Set N) ψ with hC
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨⟨⊥, by ext x; exact hN.elim x⟩, ψ, fun x ↦ hN.elim x, fun x ↦ hN.elim x,
      fun x ↦ hN.elim x, fun x ↦ hN.elim x, fun x ↦ hN.elim x⟩
  have hl0 : l ≠ 0 := (lt_of_lt_of_le (by norm_num) hl).ne'
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  have hmn' : (m : ℕ∞ω) ≤ n := le_self_add.trans hmn
  have hnk : n ≤ k := le_self_add.trans hk
  have h2n : 2 ≤ n := by
    refine le_trans ?_ hmn
    rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num]
    exact add_le_add_left (by exact_mod_cast Order.one_le_iff_ne_zero.2 hm) 1
  haveI : IsManifold 𝓘(ℝ, E) 2 N := .of_le (h2n.trans hnk)
  haveI : IsManifold 𝓘(ℝ, E') 2 M := .of_le (h2n.trans hnk)
  haveI : IsManifold 𝓘(ℝ, E) m N := .of_le (hmn'.trans hnk)
  haveI : IsManifold 𝓘(ℝ, E') m M := .of_le (hmn'.trans hnk)
  have hcorr := hψ.isCorrPair hdim hl0 hinj hVU hU hV
  set s := invFunOn ψ (U : Set N) with hs
  have hCU : ∀ p ∈ C, p ∉ U := fun p hp h ↦ by
    have := hp.1; rw [U.isOpen.frontier_eq] at this; exact this.2 h
  -- the local extensions at the points of `C`
  have hloc : ∀ p ∈ C, ∀ q, Causal.CBG.Corresponds (U : Set N) ψ p q →
      ∃ φ : OpenPartialHomeomorph N M, p ∈ φ.source ∧ φ p = q ∧
        ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') m φ φ.source ∧
        ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, E) m φ.symm φ.target ∧ EqOn φ ψ (φ.source ∩ U) := fun p hp q hc ↦ by
    obtain ⟨φ, h1, h2, h3, h4, h5, -⟩ := exists_extension hdim hm hmn hk hgN hgM hl hψ hcorr hGN hGM
      hU hV hc (hside p hp.1)
    exact ⟨φ, h1, h2, h3, h4, h5⟩
  -- an extension gives the limits of `ψ` at the points of its source
  have hlim : ∀ φ : OpenPartialHomeomorph N M, EqOn φ ψ (φ.source ∩ U) → ∀ z ∈ φ.source,
      Tendsto ψ (𝓝[U] z) (𝓝 (φ z)) := fun φ heq z hz ↦ by
    refine ((φ.continuousAt hz).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [inter_mem_nhdsWithin (U : Set N) (φ.open_source.mem_nhds hz)] with x hx
    exact heq ⟨hx.2, hx.1⟩
  have hsub : ∀ φ : OpenPartialHomeomorph N M, EqOn φ ψ (φ.source ∩ U) →
      φ.source ∩ frontier (U : Set N) ⊆ C := fun φ heq z hz ↦ by
    haveI : NeBot (𝓝[U] z) :=
      mem_closure_iff_nhdsWithin_neBot.1 (frontier_subset_closure hz.2)
    exact ⟨hz.2, φ z, Causal.CBG.corresponds_iff_mapClusterPt.2 (hlim φ heq z hz.1).mapClusterPt⟩
  haveI : Nonempty M := ⟨ψ (Classical.arbitrary N)⟩
  choose! Q hQ using fun p (hp : p ∈ C) ↦ hp.2
  set Ψ : N → M := fun x ↦ if x ∈ U then ψ x else Q x with hΨ
  have hΨU : ∀ x ∈ U, Ψ x = ψ x := fun x hx ↦ by simp [hΨ, hx]
  have hΨC : ∀ x ∈ C, Ψ x = Q x := fun x hx ↦ by simp [hΨ, hCU x hx]
  have heqΨ : ∀ φ : OpenPartialHomeomorph N M, EqOn φ ψ (φ.source ∩ U) →
      EqOn φ Ψ (φ.source ∩ (U ∪ C)) := by
    rintro φ heq z ⟨hz, hzU | hzC⟩
    · rw [hΨU z hzU]; exact heq ⟨hz, hzU⟩
    · rw [hΨC z hzC]; exact ((hQ z hzC).eq_of_tendsto (hlim φ heq z hz)).symm
  have hfr : ∀ p ∈ C, Q p ∈ frontier (V : Set M) := fun p hp ↦
    hcorr.mem_frontier_of_corresponds hp.1 (hQ p hp)
  -- a local extension at every point of `U ∪ C`
  have hall : ∀ p ∈ (U : Set N) ∪ C, ∃ φ : OpenPartialHomeomorph N M, p ∈ φ.source ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') m φ φ.source ∧
      ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, E) m φ.symm φ.target ∧ EqOn φ ψ (φ.source ∩ U) := by
    rintro p (hp | hp)
    · let φ : OpenPartialHomeomorph N M :=
        { toFun := ψ
          invFun := s
          source := U
          target := V
          map_source' := hcorr.mapsTo
          map_target' := hcorr.mapsTo_inv
          left_inv' := hcorr.leftInvOn
          right_inv' := hcorr.rightInvOn
          open_source := U.isOpen
          open_target := V.isOpen
          continuousOn_toFun := hcorr.continuousOn
          continuousOn_invFun := hcorr.continuousOn_inv }
      have h1 := ((hψ.of_le hml).inv hdim hm0 hinj).contMDiffOn
      have h2 : ((((hψ.of_le hml).isEMorphismOn hdim hm0).imageOpens U le_rfl : Opens M) : Set M) =
          V := hVU.symm
      rw [h2] at h1
      exact ⟨φ, hp, hψ.contMDiffOn.of_le hml, h1, fun x _ ↦ rfl⟩
    · obtain ⟨φ, h1, -, h3, h4, h5⟩ := hloc p hp _ (hQ p hp)
      exact ⟨φ, h1, h3, h4, h5⟩
  refine ⟨?_, Ψ, hΨU, fun p hp ↦ ?_, ?_, ?_, fun p hp ↦ ?_⟩
  · -- `C` is open in `∂U`
    refine ⟨sSup {O : Opens N | (O : Set N) ∩ frontier (U : Set N) ⊆ C}, ?_⟩
    ext p
    constructor
    · intro hp
      obtain ⟨φ, h1, -, -, h4⟩ := hall p (.inr hp)
      exact ⟨Opens.mem_sSup.2 ⟨⟨φ.source, φ.open_source⟩, hsub φ h4, h1⟩, hp.1⟩
    · rintro ⟨hpW, hpf⟩
      obtain ⟨O, hO, hpO⟩ := Opens.mem_sSup.1 hpW
      exact hO ⟨hpO, hpf⟩
  · rw [hΨC p hp, ← hVU]; exact ⟨hfr p hp, hQ p hp⟩
  · -- `Ψ` is injective on `U ∪ C`
    have hVΨ : ∀ p ∈ U, Ψ p ∈ V := fun p hp ↦ by rw [hΨU p hp]; exact hcorr.mapsTo hp
    have hCΨ : ∀ p ∈ C, Ψ p ∉ V := fun p hp h ↦ by
      have h1 := hfr p hp
      rw [V.isOpen.frontier_eq, ← hΨC p hp] at h1; exact h1.2 h
    have hs2 : τM.IsMorOn τN 2 V s := by
      have h1 := (hψ.of_le hl).inv hdim two_ne_zero hinj
      have h2 : ((hψ.of_le hl).isEMorphismOn hdim two_ne_zero).imageOpens U le_rfl = V :=
        Opens.ext hVU.symm
      rwa [h2] at h1
    have hlt : ∀ p ∈ C, ∃ y ∈ V, τM.causality.lt ⊤ y (Q p) ∨ τM.causality.lt ⊤ (Q p) y := by
      -- a point of `U` on a side of `p` is sent to one on the same side of `Q p`, along `φ`
      intro p hp
      have hPM : τM.causality.PushUp := (Metric.IsCkMetric.causality_pushUp τM
        (by norm_num) (hgM.of_le h2n)).2.1
      have hPM' := Causal.Causality.dual_pushUp.2 hPM
      have hTM := τM.causality_tarentin
      obtain ⟨y, hy, h1 | h1⟩ := hside p hp.1
      · obtain ⟨z, hz1, hz2⟩ := Causal.Causality.exists_lt_lt_of_mem_Zminus
          (τN.causality_chronalPastNeighbours.mem_Zminus p) h1
        have hz : z ∈ U := Causal.Causality.mem_of_le_of_lt_of_mem_closure hU hy
          (τN.causality.le_of_lt hz1) hz2 (frontier_subset_closure hp.1)
        exact ⟨ψ y, hcorr.mapsTo hy, .inl (hcorr.lt_of_corresponds hPM
          (hGM.isClosed_Jplus_singleton hTM _) hy hz hz1
          (Causal.Causality.Jplus_mem_nhds_of_lt hz2) (hQ p hp))⟩
      · obtain ⟨z, hz1, hz2⟩ := Causal.Causality.exists_lt_lt_of_mem_Zminus
          (C := τN.causality.dual) (τN.causality_chronalNeighbours.mem_Zplus p) h1
        have hz : z ∈ U := Causal.Causality.mem_of_le_of_lt_of_mem_closure
          (Causal.Causality.dual_causallyConvexIn.2 hU) hy
          (τN.causality.dual.le_of_lt hz1) hz2 (frontier_subset_closure hp.1)
        exact ⟨ψ y, hcorr.mapsTo hy, .inr (hcorr.dual.lt_of_corresponds hPM'
          (hGM.isClosed_Jminus_singleton hTM _) hy hz hz1
          (Causal.Causality.Jplus_mem_nhds_of_lt hz2) (hQ p hp))⟩
    rintro a ha b hb hab
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rw [hΨU a ha, hΨU b hb] at hab; exact hinj ha hb hab
    · exact absurd (hab ▸ hVΨ a ha) (hCΨ b hb)
    · exact absurd (hab ▸ hVΨ b hb) (hCΨ a ha)
    · rw [hΨC a ha, hΨC b hb] at hab
      have h1 := tendsto_of_corresponds hdim.symm hm hmn hk hgM hgN le_rfl hs2 hcorr.symm hGM hGN hV hU
        (hcorr.corresponds_symm (hQ a ha)) (hlt a ha)
      have h2 := hcorr.corresponds_symm (hQ b hb)
      rw [← hab] at h2
      exact (h2.eq_of_tendsto h1).symm
  · intro p hp
    obtain ⟨φ, h1, h2, -, h4⟩ := hall p hp
    have h5 := ((h2 p h1).contMDiffAt (φ.open_source.mem_nhds h1)).contMDiffWithinAt
      (s := (U : Set N) ∪ C)
    refine h5.congr_of_eventuallyEq ?_ (heqΨ φ h4 ⟨h1, hp⟩).symm
    filter_upwards [inter_mem_nhdsWithin ((U : Set N) ∪ C) (φ.open_source.mem_nhds h1)] with x hx
    exact (heqΨ φ h4 ⟨hx.2, hx.1⟩).symm
  · obtain ⟨φ, h1, h2, h3, h4⟩ := hall p hp
    exact ⟨φ, h1, h2, h3, heqΨ φ h4, hsub φ h4, fun e he x hx hxe i hi ↦
      hψ.1.iteratedFDeriv_pullCoordIn_eq hmn' hk hgN hgM φ.open_source h2 h4 he hx hxe hi⟩

end TimeOrientation

end Lorentz
