import Causal.SingularClosure

/-!
# The closure criterion and `≪`: push-up is enough

ETT programme, layer 1 (target `T-abs-singular-causal-criterion`, written by its audit). No label of ETT is certified; cited: `prop:GX_sing_espace_temps_topo`,
`rem:hypotheses_proposition_prop_gx` — `ETT.tex:635`. No model is imported.

`S` is closed with a dense complement; `C` is causally arc-connected and has push-up.

* `Causality.dense_compl_of_isDenseAlong`: the density half of the criterion of `Causal.SingularClosure` contains « the complement of `S` is dense ».
* **`Causality.lt_iff_through_away`**: `x ≪_U y` if and only if `x ≤_U a`, `a ≪ b` in `U ∖ S`, `b ≤_U y`, for some `a, b`. So `≪` is read from `≤` and from the `≪` off `S`.
* **`Causality.eq_of_isClosureAlong_of_lt`**: two causalities with the same `≤` and `≪` off `S`, both with the criterion, causally arc-connected and with push-up, are equal. No chronal futures are asked,
  so the statement is its own time reversal; `Causality.eq_of_isClosureAlong` asks them, and compares `≤` only.
* `Causality.lt_map_of_limit`, `Causality.weakMorphism_of_limit`: with `Causality.le_map_of_limit`, a continuous map which respects both relations near each point off `Z` is a weak morphism, if near `Z` the relations of the
  source are limits of relations off `Z`, the target is locally causally closed at the image of `Z`, the source is causally arc-connected, and both have push-up.
* **`Causality.chartIso_of_isClosureAlong`**: a homeomorphism between open sets which exchanges `S` and `S'`, and is an isomorphism off them, is an isomorphism, if both causalities have the criterion, are causally
  arc-connected and have push-up. This is the step (b′) of DEC-173, for an isomorphism regular off the singular loci.

## SCOPE (disclosed)

* Push-up cannot be dropped: `Causality.hollow` has the same `≤`, the same `≪` off `S` and the criterion (`Causality.hollow_spec`), and it is causally arc-connected when `C` is (by hand); its `≪` is another one as soon as
  `C` has a chronal relation with an end in `S`.
* That an a.e. isomorphism between open subsets of given models is an isomorphism off their singular loci is not proved here; it is a matter of their regular charts.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter Relation

universe u v

variable {M : Type u} [TopologicalSpace M] {S : Set M}

namespace Causality

variable {hS : IsClosed S} {C C₁ C₂ : Causality M} {U V : Opens M} {x y : M}

/-- The density half of the criterion contains the density of the complement: `x ≤ x` must be a limit of regular relations. -/
theorem dense_compl_of_isDenseAlong (h : C.IsDenseAlong hS) : Dense Sᶜ := by
  intro x
  by_cases hx : x ∈ S
  · refine mem_closure_iff_nhds.2 fun N hN ↦ ?_
    obtain ⟨U, hxU, hUN, hU⟩ := h x hx N hN
    obtain ⟨-, -, h1⟩ := hU x x (C.le_refl hxU)
    obtain ⟨z, -, hz⟩ := mem_closure_iff_nhds.1 h1 univ univ_mem
    exact ⟨z.1, hUN (C.le_mem_left hz).1, (C.le_mem_left hz).2⟩
  · exact subset_closure hx

/-- **`≪` is read off `S`, up to push-up**: `x ≪_U y` if and only if `x ≤_U a ≪ b ≤_U y` with `a ≪ b` in `U ∖ S`. -/
theorem lt_iff_through_away (hd : Dense Sᶜ) (hC : C.CausallyArcConnected) (hP : C.PushUp) :
    C.lt U x y ↔ ∃ a b, C.le U x a ∧ C.lt (away hS U) a b ∧ C.le U b y := by
  constructor
  · intro h
    -- a regular point between
    obtain ⟨c, hc, rfl, rfl⟩ := ((hC U le_top x y).2).1 h
    have h0 : (0 : ℝ) < 1 / 2 := by norm_num
    have h1 : (1 / 2 : ℝ) < 1 := by norm_num
    obtain ⟨w, ⟨hw, hw'⟩, hwS⟩ := hd.inter_open_nonempty _ ((C.isOpen_lt_right U (c 0)).inter (C.isOpen_lt_left U (c 1)))
      ⟨c (1 / 2), hc.lt_of_lt le_rfl h0 h1.le, hc.lt_of_lt h0.le h1 le_rfl⟩
    -- the end of a curve to it is regular
    obtain ⟨d, hd', hd0, hd1⟩ := ((hC U le_top (c 0) w).2).1 hw
    obtain ⟨l, u, hl, hu, hr⟩ := hd'.rel 1 ⟨zero_le_one, le_rfl⟩ (away hS U) away_le (by rw [hd1]; exact ⟨C.lt_mem_right hw, hwS⟩)
    obtain ⟨s, hs, hs1⟩ := exists_between (max_lt hl zero_lt_one)
    have hls : l < s := (le_max_left _ _).trans_lt hs
    have h0s : 0 < s := (le_max_right _ _).trans_lt hs
    have h2 := hr s ⟨h0s.le, hs1.le⟩ 1 ⟨zero_le_one, le_rfl⟩ hls hs1 hu
    rw [hd1] at h2
    have h3 : C.lt U (d 0) (d s) := hd'.lt_of_lt le_rfl h0s hs1.le
    rw [hd0] at h3
    exact ⟨d s, w, C.le_of_lt h3, h2, C.le_of_lt hw'⟩
  · rintro ⟨a, b, h1, h2, h3⟩
    exact ((pushUp_iff.1 hP) U).1 (((pushUp_iff.1 hP) U).2 h1 (C.lt_mono away_le h2)) h3

/-- **Uniqueness of the causality**, with push-up: the same `≤` and `≪` off `S`, and the criterion. No chronal futures are asked. -/
theorem eq_of_isClosureAlong_of_lt
    (h : ∀ U ≤ away hS ⊤, ∀ x y, (C₁.le U x y ↔ C₂.le U x y) ∧ (C₁.lt U x y ↔ C₂.lt U x y)) (h₁ : C₁.IsClosureAlong hS)
    (h₂ : C₂.IsClosureAlong hS) (a₁ : C₁.CausallyArcConnected) (a₂ : C₂.CausallyArcConnected) (p₁ : C₁.PushUp) (p₂ : C₂.PushUp) : C₁ = C₂ := by
  have hle : ∀ U x y, C₁.le U x y ↔ C₂.le U x y := fun U x y ↦ le_iff_of_isClosureAlong (fun U hU x y ↦ (h U hU x y).1) h₁ h₂
  have hd := dense_compl_of_isDenseAlong h₁.dense
  refine causality_eq_of_toPrecausality (Precausality.ext (funext fun U ↦ funext fun x ↦ funext fun y ↦ propext (hle U x y))
    (funext fun U ↦ funext fun x ↦ funext fun y ↦ propext ?_))
  rw [lt_iff_through_away (hS := hS) hd a₁ p₁, lt_iff_through_away (hS := hS) hd a₂ p₂]
  simp only [hle, (h _ away_le_top _ _).2]

/-! ### Morphisms -/

/-- **`≪` along a map**: `f` respects `≤` (for instance by `le_map_of_limit`), and `≪` near each point off a closed set `Z` with dense complement. Then it respects `≪`, if the source is causally arc-connected and
both causalities have push-up. -/
theorem lt_map_of_limit {N : Type v} [TopologicalSpace N] {C' : Causality N} {f : M → N} (hf : Continuous f) {Z : Set M} (hZ : IsClosed Z) (hd : Dense Zᶜ)
    (hC : C.CausallyArcConnected) (hP : C.PushUp) (hP' : C'.PushUp)
    (hle : ∀ (U : Opens N) (a b : M), C.le ⟨f ⁻¹' U, U.isOpen.preimage hf⟩ a b → C'.le U (f a) (f b))
    (hoff : ∀ x ∉ Z, ∀ U : Opens N, f x ∈ U → ∃ W : Opens M, x ∈ W ∧ ∀ a b, C.lt W a b → C'.lt U (f a) (f b))
    {U : Opens N} {a b : M} (hab : C.lt ⟨f ⁻¹' U, U.isOpen.preimage hf⟩ a b) : C'.lt U (f a) (f b) := by
  obtain ⟨p, q, h1, h2, h3⟩ := (lt_iff_through_away (hS := hZ) hd hC hP).1 hab
  have h4 : C'.lt U (f p) (f q) := by
    have hch := (C.glues _ {W | ∀ a b, C.lt W a b → C'.lt U (f a) (f b)} (fun x hx ↦ by
      obtain ⟨W, h1, h2⟩ := hoff x hx.2 U hx.1
      exact ⟨W, h2, h1⟩) _ le_rfl p q).2 h2
    clear h1 h2 h3 hab
    induction hch with
    | single h1 => obtain ⟨W, hW, h1⟩ := h1; exact hW _ _ (C.lt_mono inf_le_right h1)
    | tail _ h1 ih => obtain ⟨W, hW, h1⟩ := h1; exact C'.lt_trans ih (hW _ _ (C.lt_mono inf_le_right h1))
  exact ((pushUp_iff.1 hP') U).1 (((pushUp_iff.1 hP') U).2 (hle U _ _ h1) h4) (hle U _ _ h3)

/-- **A map which respects both relations off a thin closed set is a weak morphism**: the hypotheses of `le_map_of_limit` and of `lt_map_of_limit`. Nothing is asked of `f` on `Z` but continuity. -/
theorem weakMorphism_of_limit {N : Type v} [TopologicalSpace N] {C' : Causality N} {f : M → N} (hf : Continuous f) {Z : Set M} {hZ : IsClosed Z}
    (hoff : ∀ x ∉ Z, ∀ U : Opens N, f x ∈ U → ∃ W : Opens M, x ∈ W ∧ (∀ a b, C.le W a b → C'.le U (f a) (f b)) ∧ ∀ a b, C.lt W a b → C'.lt U (f a) (f b))
    (hlim : C.IsDenseAlong hZ)
    (hcl : ∀ x ∈ Z, ∀ O ∈ 𝓝 (f x), ∃ U : Opens N, f x ∈ U ∧ (U : Set N) ⊆ O ∧
      closure {z : N × N | C'.le U z.1 z.2} ∩ (U : Set N) ×ˢ (U : Set N) ⊆ {z | C'.le U z.1 z.2})
    (hC : C.CausallyArcConnected) (hP : C.PushUp) (hP' : C'.PushUp) : WeakMorphism C C' f := by
  have hle : ∀ (U : Opens N) (a b : M), C.le ⟨f ⁻¹' U, U.isOpen.preimage hf⟩ a b → C'.le U (f a) (f b) := fun U a b h ↦
    le_map_of_limit (hZ := hZ) hf (fun x hx U hU ↦ (hoff x hx U hU).imp fun _ h ↦ ⟨h.1, h.2.1⟩) hlim hcl h
  refine ⟨hf, fun x U hx ↦ ⟨⟨f ⁻¹' U, U.isOpen.preimage hf⟩, hx, fun _ h ↦ h, fun a b h ↦ hle U a b h, fun a b h ↦ ?_⟩⟩
  exact lt_map_of_limit hf hZ (dense_compl_of_isDenseAlong hlim) hC hP hP' hle (fun x hx U hU ↦ (hoff x hx U hU).imp fun _ h ↦ ⟨h.1, h.2.2⟩) h

/-! ### Isomorphisms -/

section Iso

variable {X : Type v} [TopologicalSpace X] {D : Causality X} {S' : Set X} {hS' : IsClosed S'} {e : OpenPartialHomeomorph M X}

theorem chartImage_symm_of_le {W : Opens M} (hW : W ≤ chartSource e) : chartImage e.symm (chartImage e W) = W := by
  ext z
  constructor
  · rintro ⟨_, ⟨-, w, ⟨hw, hwW⟩, rfl⟩, rfl⟩
    rw [e.left_inv hw]; exact hwW
  · exact fun hz ↦ ⟨e z, ⟨e.map_source (hW hz), z, ⟨hW hz, hz⟩, rfl⟩, e.left_inv (hW hz)⟩

theorem chartImage_le_symm {W : Opens M} : chartImage e W ≤ chartSource e.symm := by
  rintro _ ⟨z, ⟨hz, -⟩, rfl⟩; exact e.map_source hz

/-- One direction for `≤`: relations go through a chart which respects them off `S`. -/
theorem le_chartImage_of_isClosureAlong (hSe : ∀ z ∈ e.source, z ∈ S ↔ e z ∈ S')
    (hoff : ∀ W ≤ chartSource e, W ≤ away hS ⊤ → ∀ a b, C.le W a b → D.le (chartImage e W) (e a) (e b))
    (h₁ : C.IsDenseAlong hS) (h₂ : D.IsClosedAlong hS') (hU : U ≤ chartSource e) (hxy : C.le U x y) :
    D.le (chartImage e U) (e x) (e y) := by
  have hmono : ∀ {W W' : Opens M}, W ≤ W' → chartImage e W ≤ chartImage e W' := fun h ↦ by
    rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩; exact ⟨z, ⟨h1, h h2⟩, rfl⟩
  have hch := (C.glues U {O | ∀ a b, C.le O a b → D.le (chartImage e U) (e a) (e b)} (fun z hz ↦ by
    by_cases hzS : z ∈ S
    · obtain ⟨W, hzW, hWU, hc⟩ := h₂ (e z) ((hSe z (hU hz)).1 hzS) (chartImage e U) ((chartImage e U).isOpen.mem_nhds (mem_chartImage_of_mem (hU hz) hz))
      have hN : (U : Set M) ∩ e ⁻¹' W ∈ 𝓝 z :=
        inter_mem (U.isOpen.mem_nhds hz) ((e.continuousAt (hU hz)).preimage_mem_nhds (W.isOpen.mem_nhds hzW))
      obtain ⟨O, hzO, hON, hdO⟩ := h₁ z hzS _ hN
      refine ⟨O, fun a b hab ↦ D.le_mono hWU (hc _ _ ?_), hzO⟩
      obtain ⟨ha, hb, hcab⟩ := hdO a b hab
      have hcont : ContinuousAt (Prod.map e e) (a, b) :=
        (e.continuousAt (hU (hON ha).1)).prodMap (e.continuousAt (hU (hON hb).1))
      refine ⟨(hON ha).2, (hON hb).2, hcont.continuousWithinAt.mem_closure hcab fun p hp ↦ ?_⟩
      have h1 := hoff (away hS O) (fun w hw ↦ hU (hON hw.1).1) away_le_top _ _ hp
      refine D.le_mono ?_ h1
      rintro _ ⟨w, ⟨hw, hwO, hwS⟩, rfl⟩
      exact ⟨(hON hwO).2, fun h2 ↦ hwS ((hSe w hw).2 h2)⟩
    · exact ⟨away hS U, fun a b hab ↦ D.le_mono (hmono away_le) (hoff _ (away_le.trans hU) away_le_top _ _ hab), hz, hzS⟩) U le_rfl x y).1 hxy
  clear hxy
  induction hch with
  | single h1 => obtain ⟨O, hO, h1⟩ := h1; exact hO _ _ (C.le_mono inf_le_right h1)
  | tail _ h1 ih => obtain ⟨O, hO, h1⟩ := h1; exact D.le_trans ih (hO _ _ (C.le_mono inf_le_right h1))

/-- **An isomorphism off the singular sets is an isomorphism**: `e` exchanges `S` and `S'`, preserves `≤` and `≪` on the open sets off `S`; both causalities have the criterion, are causally arc-connected and have push-up. -/
theorem chartIso_of_isClosureAlong (hSe : ∀ z ∈ e.source, z ∈ S ↔ e z ∈ S')
    (hoff : ∀ W ≤ chartSource e, W ≤ away hS ⊤ → ∀ a ∈ W, ∀ b ∈ W,
      (C.le W a b ↔ D.le (chartImage e W) (e a) (e b)) ∧ (C.lt W a b ↔ D.lt (chartImage e W) (e a) (e b)))
    (h₁ : C.IsClosureAlong hS) (h₂ : D.IsClosureAlong hS') (a₁ : C.CausallyArcConnected) (a₂ : D.CausallyArcConnected) (p₁ : C.PushUp) (p₂ : D.PushUp) :
    ChartIso C D e := by
  intro U hU x hx y hy
  have hsym : ∀ z ∈ e.symm.source, z ∈ S' ↔ e.symm z ∈ S := fun z hz ↦ by
    have := hSe (e.symm z) (e.map_target hz)
    rw [e.right_inv hz] at this; exact this.symm
  -- the inverse off `S'`
  have hoff' : ∀ W ≤ chartSource e.symm, W ≤ away hS' ⊤ → ∀ a b, D.le W a b → C.le (chartImage e.symm W) (e.symm a) (e.symm b) := by
    intro W hW hWS a b hab
    have hW1 : chartImage e.symm W ≤ chartSource e := chartImage_le_symm (e := e.symm)
    have hW2 : chartImage e.symm W ≤ away hS ⊤ := by
      rintro _ ⟨z, ⟨hz, hzW⟩, rfl⟩
      exact ⟨trivial, fun h ↦ (hWS hzW).2 ((hsym z hz).2 h)⟩
    have ha := D.le_mem_left hab
    have hb := D.le_mem_right hab
    have h3 : chartImage e (chartImage e.symm W) = W := chartImage_symm_of_le (e := e.symm) hW
    refine (hoff _ hW1 hW2 _ (mem_chartImage_of_mem (hW ha) ha) _ (mem_chartImage_of_mem (hW hb) hb)).1.2 ?_
    rw [h3, e.right_inv (hW ha), e.right_inv (hW hb)]; exact hab
  have hle : ∀ a ∈ U, ∀ b ∈ U, C.le U a b ↔ D.le (chartImage e U) (e a) (e b) := by
    refine fun a ha b hb ↦ ⟨le_chartImage_of_isClosureAlong hSe (fun W hW hWS a b h ↦
      (hoff W hW hWS a (C.le_mem_left h) b (C.le_mem_right h)).1.1 h) h₁.dense h₂.closed hU, fun h ↦ ?_⟩
    have h1 := le_chartImage_of_isClosureAlong (e := e.symm) (hS := hS') (hS' := hS) hsym hoff' h₂.dense h₁.closed chartImage_le_symm h
    rwa [chartImage_symm_of_le hU, e.left_inv (hU ha), e.left_inv (hU hb)] at h1
  refine ⟨hle x hx y hy, ?_⟩
  have hd := dense_compl_of_isDenseAlong h₁.dense
  have hd' := dense_compl_of_isDenseAlong h₂.dense
  have haway : chartImage e (away hS U) = away hS' (chartImage e U) := by
    ext w
    constructor
    · rintro ⟨z, ⟨hz, hzU, hzS⟩, rfl⟩; exact ⟨⟨z, ⟨hz, hzU⟩, rfl⟩, fun h ↦ hzS ((hSe z hz).2 h)⟩
    · rintro ⟨⟨z, ⟨hz, hzU⟩, rfl⟩, hzS⟩; exact ⟨z, ⟨hz, hzU, fun h ↦ hzS ((hSe z hz).1 h)⟩, rfl⟩
  rw [lt_iff_through_away (hS := hS) hd a₁ p₁, lt_iff_through_away (hS := hS') hd' a₂ p₂]
  constructor
  · rintro ⟨a, b, h3, h4, h5⟩
    have ha := C.lt_mem_left h4
    have hb := C.lt_mem_right h4
    refine ⟨e a, e b, (hle _ hx _ ha.1).1 h3, ?_, (hle _ hb.1 _ hy).1 h5⟩
    rw [← haway]
    exact (hoff _ (away_le.trans hU) away_le_top a ha b hb).2.1 h4
  · rintro ⟨a, b, h3, h4, h5⟩
    rw [← haway] at h4
    obtain ⟨a', ⟨-, ha'⟩, rfl⟩ := D.lt_mem_left h4
    obtain ⟨b', ⟨-, hb'⟩, rfl⟩ := D.lt_mem_right h4
    exact ⟨a', b', (hle _ hx _ ha'.1).2 h3, (hoff _ (away_le.trans hU) away_le_top a' ha' b' hb').2.2 h4, (hle _ hb'.1 _ hy).2 h5⟩

end Iso

end Causality

end Causal
