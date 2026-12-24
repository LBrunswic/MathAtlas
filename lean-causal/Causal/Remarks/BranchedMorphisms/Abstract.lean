import Causal.GXSingularDEC25
import Causal.CurveComponents
import Causal.Remarks.SingularLocallyClosed

/-!
# Weak morphisms across a closed set of bad points

No ETT label is certified here. This module is the model-free half of the target
`T-loc-branched-morphisms` (`rem:hypotheses_proposition_prop_gx`, `ETT.tex:635`).

* `LocMonoAt C C' f x`: near `x`, `f` maps the causal relation of `C` into that of `C'`: the causal half
  of the local condition of a weak morphism (`def:category_topological_spacetimes`).
* `le_of_locMonoAt`: on an open set of such points the relations are carried over, by the gluing field.
* `AxisApprox D Z y`: near `y`, a causal relation between two points of the closed set `Z` is a limit
  of causal relations of the complement of `Z`. `AxisApprox.of_chartIso` reads it in a chart.
* **`locMonoAt_of_axisApprox`**: if `f` is continuous, `C` causally arc-connected, `C'` locally causally
  closed at `f x`, and `LocMonoAt` holds near `x` off a closed set `Z` with `AxisApprox C Z x`, then it holds
  at `x`. A causal curve is cut at its first and last hits of `Z`.
* **`weakMorphism_of_locMonoAt`**: the chronological half follows from the causal one, when `C'` is causally
  plain with push-up and `f` is open at the points of a dense set.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter Relation

namespace BranchedMorphisms

universe u v w

variable {M : Type u} [TopologicalSpace M] {N : Type v} [TopologicalSpace N]
  {C : Causality M} {C' : Causality N} {f : M → N}

/-- The causal half of the local condition of a weak morphism at `x`. -/
def LocMonoAt (C : Causality M) (C' : Causality N) (f : M → N) (x : M) : Prop :=
  ∀ U : Opens N, f x ∈ U → ∃ V : Opens M, x ∈ V ∧ MapsTo f V U ∧
    ∀ ⦃y z : M⦄, C.le V y z → C'.le U (f y) (f z)

/-- On an open set of points where `f` is locally monotone, `f` carries `≤_O` into `≤_U`. -/
theorem le_of_locMonoAt {O : Opens M} {U : Opens N} (hOU : MapsTo f O U)
    (h : ∀ x ∈ O, LocMonoAt C C' f x) {y z : M} (hyz : C.le O y z) : C'.le U (f y) (f z) := by
  have hchain := (C.glues O {V | ∀ ⦃a b : M⦄, C.le V a b → C'.le U (f a) (f b)} (fun x hx => by
    obtain ⟨V, hxV, -, hV⟩ := h x hx U (hOU hx)
    exact ⟨V, hV, hxV⟩) O le_rfl y z).1 hyz
  clear hyz
  induction hchain with
  | single hl =>
    obtain ⟨V, hV, hl⟩ := hl
    exact hV (C.le_mono inf_le_right hl)
  | tail _ hl ih =>
    obtain ⟨V, hV, hl⟩ := hl
    exact C'.le_trans ih (hV (C.le_mono inf_le_right hl))

/-- The complement of a closed set, as an open set. -/
def offOpens {X : Type*} [TopologicalSpace X] {Z : Set X} (hZ : IsClosed Z) : Opens X :=
  ⟨Zᶜ, hZ.isOpen_compl⟩

theorem mem_offOpens {X : Type*} [TopologicalSpace X] {Z : Set X} {hZ : IsClosed Z} {x : X} :
    x ∈ offOpens hZ ↔ x ∉ Z := Iff.rfl

/-- **Near `y`, a causal relation between two points of `Z` is a limit of causal relations off `Z`.** -/
def AxisApprox (C : Causality M) {Z : Set M} (hZ : IsClosed Z) (x : M) : Prop :=
  ∀ O : Opens M, x ∈ O → ∃ V : Opens M, x ∈ V ∧ V ≤ O ∧ ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, C.le V z₁ z₂ →
    (z₁, z₂) ∈ closure {p : M × M | C.le (V ⊓ offOpens hZ) p.1 p.2}

/-- **`AxisApprox` read in a chart isomorphism** sending the closed set `Z` into `Z'`. -/
theorem AxisApprox.of_chartIso {X : Type w} [TopologicalSpace X] {D : Causality X}
    {e : OpenPartialHomeomorph M X} (h : ChartIso C D e) {Z : Set M} (hZ : IsClosed Z) {Z' : Set X}
    (hZ' : IsClosed Z') {x : M} (hx : x ∈ e.source) (hsub : ∀ p ∈ e.source, p ∈ Z → e p ∈ Z')
    (hD : AxisApprox D hZ' (e x)) : AxisApprox C hZ x := by
  intro O hxO
  obtain ⟨V, hxV, hVO, hV⟩ := hD (chartImage e O) (mem_chartImage_of_mem hx hxO)
  have hVt : ∀ {y}, y ∈ V → y ∈ e.target ∧ e.symm y ∈ O := fun {y} hy => by
    obtain ⟨q, ⟨hq, hqO⟩, rfl⟩ := hVO hy
    exact ⟨e.map_source hq, by rw [e.left_inv hq]; exact hqO⟩
  let pre : Opens X → Opens M := fun W => ⟨e.source ∩ e ⁻¹' W, e.isOpen_inter_preimage W.isOpen⟩
  have hpre : ∀ W : Opens X, W ≤ V → chartImage e (pre W) = W := by
    intro W hWV
    ext y
    constructor
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩
      exact hp.2
    · intro hy
      have hyt := (hVt (hWV hy)).1
      exact ⟨e.symm y, ⟨e.map_target hyt, e.map_target hyt, by
        show e (e.symm y) ∈ W
        rw [e.right_inv hyt]; exact hy⟩, e.right_inv hyt⟩
  have hsrc : ∀ W : Opens X, pre W ≤ chartSource e := fun W p hp => hp.1
  refine ⟨pre V, ⟨hx, hxV⟩, fun p hp => ?_, fun z₁ h₁ z₂ h₂ hle => ?_⟩
  · have := (hVt hp.2).2
    rwa [e.left_inv hp.1] at this
  · have hz₁ := C.le_mem_left hle
    have hz₂ := C.le_mem_right hle
    have hD' := (h (pre V) (hsrc V) z₁ hz₁ z₂ hz₂).1.1 hle
    rw [hpre V le_rfl] at hD'
    have hcl := hV _ (hsub _ hz₁.1 h₁) _ (hsub _ hz₂.1 h₂) hD'
    have hc : ContinuousAt (Prod.map e.symm e.symm) (e z₁, e z₂) :=
      (e.continuousAt_symm (e.map_source hz₁.1)).prodMap (e.continuousAt_symm (e.map_source hz₂.1))
    have key := hc.continuousWithinAt.mem_closure (t := {p : M × M |
      C.le (pre V ⊓ offOpens hZ) p.1 p.2}) hcl (by
        rintro ⟨a, b⟩ hab
        have ha := D.le_mem_left hab
        have hb := D.le_mem_right hab
        have hat := (hVt ha.1).1
        have hbt := (hVt hb.1).1
        set W := V ⊓ offOpens hZ' with hW
        have hle' : W ≤ V := inf_le_left
        have mema : ∀ {c}, c ∈ W → e.symm c ∈ pre W := fun {c} hc => by
          have hct := (hVt (hle' hc)).1
          exact ⟨e.map_target hct, by show e (e.symm c) ∈ W; rw [e.right_inv hct]; exact hc⟩
        have hC := (h (pre W) (hsrc W) _ (mema ha) _ (mema hb)).1.2 (by
          rw [hpre W hle', e.right_inv hat, e.right_inv hbt]; exact hab)
        refine C.le_mono (fun p hp => ?_) hC
        exact ⟨⟨hp.1, hle' hp.2⟩, fun hpZ => hp.2.2 (hsub p hp.1 hpZ)⟩)
    simpa only [Prod.map_apply, e.left_inv hz₁.1, e.left_inv hz₂.1] using key

/-- **Local monotonicity extends across `Z`.** -/
theorem locMonoAt_of_axisApprox (hf : Continuous f) (hcac : C.CausallyArcConnected) {Z : Set M}
    (hZ : IsClosed Z) {x : M} {W : Opens M} (hxW : x ∈ W)
    (hoff : ∀ p ∈ W, p ∉ Z → LocMonoAt C C' f p)
    (hcl : ∀ S ∈ 𝓝 (f x), ∃ U : Opens N, f x ∈ U ∧ (U : Set N) ⊆ S ∧
      ∀ a ∈ U, ∀ b ∈ U, (a, b) ∈ closure {z : N × N | C'.le U z.1 z.2} → C'.le U a b)
    (happ : AxisApprox C hZ x) : LocMonoAt C C' f x := by
  intro U₀ hU₀
  obtain ⟨U, hxU, hUU₀, hU⟩ := hcl U₀ (U₀.isOpen.mem_nhds hU₀)
  obtain ⟨V, hxV, hVO, hV⟩ := happ (W ⊓ ⟨f ⁻¹' U, U.isOpen.preimage hf⟩) ⟨hxW, hxU⟩
  have hVU : MapsTo f V U := fun p hp => (hVO hp).2
  refine ⟨V, hxV, fun p hp => hUU₀ (hVU hp), fun y z hyz => C'.le_mono hUU₀ ?_⟩
  set Voff := V ⊓ offOpens hZ
  have hstep : ∀ {a b}, C.le Voff a b → C'.le U (f a) (f b) := fun hab =>
    le_of_locMonoAt (O := Voff) (fun p (hp : p ∈ Voff) => hVU hp.1)
      (fun p (hp : p ∈ Voff) => hoff p (hVO hp.1).1 hp.2) hab
  -- a limit of relations off `Z`, between points of `V`, is carried to a relation of `U`
  have hlim : ∀ {a b}, a ∈ V → b ∈ V → (a, b) ∈ closure {p : M × M | C.le Voff p.1 p.2} →
      C'.le U (f a) (f b) := fun {a b} ha hb hab => by
    refine hU _ (hVU ha) _ (hVU hb) ?_
    exact (hf.prodMap hf).continuousAt.continuousWithinAt.mem_closure
      (f := Prod.map f f) hab (fun p hp => hstep hp)
  obtain ⟨c, hc, rfl, rfl⟩ := (hcac V le_top y z).1.1 hyz
  have hcont : ContinuousOn c (Icc 0 1) := CurveOn.continuousOn C.isRelFamily_le hc
  have hpiece : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ 1 → (∀ r ∈ Icc s t, c r ∉ Z) →
      C.le Voff (c s) (c t) := fun {s t} hs hst ht hoffZ => by
    have hc' : C.CausalCurveOn Voff c s t :=
      CurveOn.restrict hc hs ht inf_le_left fun r hr =>
        ⟨hc.mem r ⟨hs.trans hr.1, hr.2.trans ht⟩, hoffZ r hr⟩
    exact hc'.le_of_le le_rfl hst le_rfl
  set T := Icc (0 : ℝ) 1 ∩ c ⁻¹' Z with hT
  have hTc : IsCompact T := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc hZ) inter_subset_left
  rcases T.eq_empty_or_nonempty with hTe | hTn
  · refine hstep (hpiece le_rfl zero_le_one le_rfl fun r hr hrZ => ?_)
    have : r ∈ T := ⟨hr, hrZ⟩
    rw [hTe] at this
    exact this
  obtain ⟨s₁, hs₁, hmin⟩ := hTc.exists_isLeast hTn
  obtain ⟨s₂, hs₂, hmax⟩ := hTc.exists_isGreatest hTn
  have h12 : s₁ ≤ s₂ := hmin hs₂
  have hmem : ∀ {s}, s ∈ Icc (0 : ℝ) 1 → c s ∈ V := fun hs => hc.mem _ hs
  -- up to the first hit
  have hA : C'.le U (f (c 0)) (f (c s₁)) := by
    rcases hs₁.1.1.eq_or_lt with h0 | h0
    · rw [← h0]; exact C'.le_refl (hVU (hmem ⟨le_rfl, zero_le_one⟩))
    refine hlim (hmem ⟨le_rfl, zero_le_one⟩) (hmem hs₁.1) ?_
    have hne : (𝓝[Ico 0 s₁] s₁).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico h0.ne]; exact right_mem_Icc.2 h0.le
    have ht : Tendsto (fun s => (c 0, c s)) (𝓝[Ico 0 s₁] s₁) (𝓝 (c 0, c s₁)) :=
      tendsto_const_nhds.prodMk_nhds ((hcont s₁ hs₁.1).mono
        (fun r hr => ⟨hr.1, hr.2.le.trans hs₁.1.2⟩))
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hpiece le_rfl hs.1 (hs.2.le.trans hs₁.1.2) fun r hr hrZ =>
      absurd (hmin ⟨⟨hr.1, hr.2.trans (hs.2.le.trans hs₁.1.2)⟩, hrZ⟩) (not_le.2 (hr.2.trans_lt hs.2))
  -- between the first and the last hit
  have hB : C'.le U (f (c s₁)) (f (c s₂)) :=
    hlim (hmem hs₁.1) (hmem hs₂.1) (hV _ hs₁.2 _ hs₂.2 (hc.le_of_le hs₁.1.1 h12 hs₂.1.2))
  -- after the last hit
  have hD : C'.le U (f (c s₂)) (f (c 1)) := by
    rcases hs₂.1.2.eq_or_lt with h1 | h1
    · rw [h1]; exact C'.le_refl (hVU (hmem ⟨zero_le_one, le_rfl⟩))
    refine hlim (hmem hs₂.1) (hmem ⟨zero_le_one, le_rfl⟩) ?_
    have hne : (𝓝[Ioc s₂ 1] s₂).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc h1.ne]; exact left_mem_Icc.2 h1.le
    have ht : Tendsto (fun s => (c s, c 1)) (𝓝[Ioc s₂ 1] s₂) (𝓝 (c s₂, c 1)) :=
      Tendsto.prodMk_nhds ((hcont s₂ hs₂.1).mono
        (fun r hr => ⟨hs₂.1.1.trans hr.1.le, hr.2⟩)) tendsto_const_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hpiece (hs₂.1.1.trans hs.1.le) hs.2 le_rfl fun r hr hrZ =>
      absurd (hmax ⟨⟨hs₂.1.1.trans (hs.1.le.trans hr.1), hr.2⟩, hrZ⟩) (not_le.2 (hs.1.trans_le hr.1))
  exact C'.le_trans hA (C'.le_trans hB hD)

/-- **The chronological half is free**: a continuous map locally monotone for `≤` at every point, open at
the points of a dense set, from a causally arc-connected spacetime to a causally plain one with
push-up, is a weak morphism. -/
theorem weakMorphism_of_locMonoAt (hf : Continuous f) (hcac : C.CausallyArcConnected)
    (hplain : C'.CausallyPlain) (hpush : C'.PushUp) {R : Set M} (hR : Dense R)
    (hopen : ∀ p ∈ R, 𝓝 (f p) ≤ map f (𝓝 p)) (h : ∀ x, LocMonoAt C C' f x) :
    WeakMorphism C C' f := by
  refine ⟨hf, fun x U hxU => ?_⟩
  obtain ⟨V, hxV, hVU, hV⟩ := h x U hxU
  refine ⟨V, hxV, hVU, hV, fun y z hyz => ?_⟩
  have hpu := (Causality.pushUpOn_top.2 hpush) U le_top
  obtain ⟨c, hc, rfl, rfl⟩ := (hcac V le_top y z).2.1 hyz
  let O : Set M := {w | C.lt V (c 0) w} ∩ {w | C.lt V w (c 1)}
  have hO : IsOpen O := (C.isOpen_lt_right V _).inter (C.isOpen_lt_left V _)
  have hOn : O.Nonempty := ⟨c (1 / 2), hc.lt_of_lt le_rfl (by norm_num) (by norm_num),
    hc.lt_of_lt (by norm_num) (by norm_num) le_rfl⟩
  obtain ⟨p, hpO, hpR⟩ := hR.inter_open_nonempty O hO hOn
  have hfO : f '' O ∈ 𝓝 (f p) := hopen p hpR (image_mem_map (hO.mem_nhds hpO))
  have hsub : f '' O ⊆ C'.Jplus U {f (c 0)} := by
    rintro _ ⟨w, hw, rfl⟩
    exact Precausality.mem_Jplus_singleton.2 (hV (C.le_of_lt hw.1))
  have hint : f p ∈ interior (C'.Jplus U {f (c 0)}) :=
    mem_interior_iff_mem_nhds.2 (mem_of_superset hfO hsub)
  obtain ⟨_, ⟨w, hw, rfl⟩, hwI⟩ := mem_closure_iff_nhds.1 ((hplain U _).1 hint) _ hfO
  exact (hpu).1 (Precausality.mem_Iplus_singleton.1 hwI) (hV (C.le_of_lt hw.2))

/-- An open weak morphism is a strong morphism: relations glue. -/
theorem _root_.Causal.WeakMorphism.strongMorphism_of_isOpenMap (h : WeakMorphism C C' f)
    (ho : IsOpenMap f) : StrongMorphism C C' f := by
  refine ⟨h.continuous, ho, fun U V hV y z hyz => ?_, fun U V hV y z hyz => ?_⟩
  · refine le_of_locMonoAt (fun p hp => ?_) (fun x _ U' hx => ?_) hyz
    · have : p ∈ (V : Set M) := hp
      rwa [hV] at this
    · obtain ⟨V', h1, h2, h3, -⟩ := h.local_mono x U' hx
      exact ⟨V', h1, h2, h3⟩
  · have hchain := (C.glues V {V' | ∀ ⦃a b : M⦄, C.lt V' a b → C'.lt U (f a) (f b)} (fun x hx => by
      have hx' : x ∈ (V : Set M) := hx
      rw [hV] at hx'
      obtain ⟨V', h1, -, -, h4⟩ := h.local_mono x U hx'
      exact ⟨V', h4, h1⟩) V le_rfl y z).2 hyz
    clear hyz
    induction hchain with
    | single hl =>
      obtain ⟨V', hV', hl⟩ := hl
      exact hV' (C.lt_mono inf_le_right hl)
    | tail _ hl ih =>
      obtain ⟨V', hV', hl⟩ := hl
      exact C'.lt_trans ih (hV' (C.lt_mono inf_le_right hl))

end BranchedMorphisms

end Causal
