import Causal.Remarks.SingularBTZExists.Future
import Causal.Remarks.SingularRestart.Local

/-!
# The common part of two BTZ-extensions is open

Programme target `T-loc-singular-btz-extension-exists` (layer 3). No label is marked.

`E₁`, `E₂` are BTZ-extensions of `M₀`. A point `x` of `E₁` has the counterpart `y` in `E₂` when `E₁.fut x = E₂.fut y`. `E₁.common E₂` is the
set of the points of `E₁` with a counterpart, and `θ` a map that sends each to its counterpart (`IsCounterpart`).

* **`isOpen_common`**, **`isMorOn_counterpart`**: `E₁.common E₂` is open, and `θ` is a morphism on it.

## The argument at a point `x` outside `M₀`

`x` and `θ x` are BTZ points. On an open set `U ⊆ J⁺(x)` the map `θ` is defined, continuous, injective, and on the regular points it is the
identity of `M₀`: so it is a morphism on `U`, the BTZ points of `U` included (`isMorOn_of_subset_Jplus`). `U` contains the part of the BTZ
line just after `x`. Along it `θ` reads in charts as one rotation-translation (`SingularRestart.exists_chart_of_sing`, run to the past), which
gives a chart `χ` at `x`, equal to `θ` near these points, so on the regular points near `x`, by rigidity. By continuity `χ` sends each
point near `x` to a counterpart: so they are all in `E₁.common E₂`, those before `x` too.

## SCOPE (disclosed)

* `θ` has no meaning off `E₁.common E₂`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace SingularRigid SingularGeneral

namespace SingularCBG

universe u v w

namespace BTZExtension

variable {M₀ : Type u} [TopologicalSpace M₀] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₀] {C₀ : Causality M₀}

/-- The points of `E₁` with a counterpart in `E₂`. -/
def common (E₁ : BTZExtension.{u, v} C₀) (E₂ : BTZExtension.{u, w} C₀) : Set E₁.carrier := {x | ∃ y, E₁.fut x = E₂.fut y}

/-- `θ` sends each point with a counterpart to it. -/
def IsCounterpart (E₁ : BTZExtension.{u, v} C₀) (E₂ : BTZExtension.{u, w} C₀) (θ : E₁.carrier → E₂.carrier) : Prop :=
  ∀ x ∈ E₁.common E₂, E₁.fut x = E₂.fut (θ x)

theorem exists_isCounterpart (h₀ : IsMassSpacetime (Ici 0) C₀) (E₁ : BTZExtension.{u, v} C₀) (E₂ : BTZExtension.{u, w} C₀) :
    ∃ θ, E₁.IsCounterpart E₂ θ := by
  classical
  haveI := h₀.connected
  haveI : Nonempty E₂.carrier := (inferInstance : Nonempty M₀).map E₂.emb
  exact ⟨fun x ↦ if h : x ∈ E₁.common E₂ then h.choose else Classical.arbitrary _, fun x hx ↦ by
    simp only [dif_pos hx]; exact hx.choose_spec⟩

variable {E₁ : BTZExtension.{u, v} C₀} {E₂ : BTZExtension.{u, w} C₀} {θ : E₁.carrier → E₂.carrier}

/-- The image of `M₀`, an open set. -/
def rangeOpens (E : BTZExtension.{u, v} C₀) (h₀ : IsMassSpacetime (Ici 0) C₀) : Opens E.carrier :=
  ⟨range E.emb, (E.isOpenEmbedding h₀.covered).isOpen_range⟩

theorem reg_subset_range (E : BTZExtension.{u, v} C₀) : Reg (Flat.isom 2) (Minkowski 2) E.carrier ⊆ range E.emb := fun x hx ↦ by
  by_contra h
  exact SFALocal.sing_subset 0 (E.isBTZ.5 h) hx

theorem emb_mem_common (h₀ : IsMassSpacetime (Ici 0) C₀) (m : M₀) : E₁.emb m ∈ E₁.common E₂ :=
  ⟨E₂.emb m, by rw [E₁.fut_emb h₀, E₂.fut_emb h₀]⟩

theorem IsCounterpart.emb (h₀ : IsMassSpacetime (Ici 0) C₀) (hθ : E₁.IsCounterpart E₂ θ) (m : M₀) : θ (E₁.emb m) = E₂.emb m :=
  E₂.fut_injective (by rw [← hθ _ (emb_mem_common h₀ m), E₁.fut_emb h₀, E₂.fut_emb h₀])

theorem IsCounterpart.injOn (hθ : E₁.IsCounterpart E₂ θ) : InjOn θ (E₁.common E₂) := fun x hx y hy h ↦
  E₁.fut_injective (by rw [hθ x hx, hθ y hy, h])

/-- On `M₀` the counterpart is the identity of `M₀`, a morphism. -/
theorem IsCounterpart.isMorOn_range (h₀ : IsMassSpacetime (Ici 0) C₀) (hθ : E₁.IsCounterpart E₂ θ) :
    IsMorOn (Flat.isom 2) (Minkowski 2) (E₁.rangeOpens h₀) θ := by
  haveI := h₀.connected
  have h1 := isMorOn_top_of_injective h₀.covered E₁.covered E₁.isBTZ.3 E₁.isBTZ.4
  have h2 := isMorOn_top_of_injective h₀.covered E₂.covered E₂.isBTZ.3 E₂.isBTZ.4
  have h3 := h1.inv E₁.isBTZ.4.injOn (V := E₁.rangeOpens h₀) (by rw [Opens.coe_top, image_univ]; rfl)
  refine (h2.comp h3 fun _ _ ↦ trivial).congr ?_
  rintro _ ⟨m, rfl⟩
  have h4 : invFunOn E₁.emb (⊤ : Opens M₀) (E₁.emb m) = m := E₁.isBTZ.4.injOn.leftInvOn_invFunOn (mem_univ m)
  rw [comp_apply, h4, hθ.emb h₀]

/-- **On an open set of `J⁺(x)`, `x` with a counterpart, the counterpart is a morphism**, BTZ points included. -/
theorem isMorOn_of_subset_Jplus (h₀ : IsMassSpacetime (Ici 0) C₀) (hθ : E₁.IsCounterpart E₂ θ) {x : E₁.carrier} (hx : x ∈ E₁.common E₂)
    {U : Opens E₁.carrier} (hU : ∀ z ∈ U, E₁.causality.le ⊤ x z) : IsMorOn (Flat.isom 2) (Minkowski 2) U θ := by
  have hUc : ∀ z ∈ U, z ∈ E₁.common E₂ := fun z hz ↦ exists_fut_eq_of_le h₀ (hθ x hx) (hU z hz)
  let h : U → E₂.carrier := fun z ↦ θ z
  have hinj : Injective h := fun a b hab ↦ Subtype.ext (hθ.injOn (hUc a a.2) (hUc b b.2) hab)
  have hcont : Continuous h := by
    refine continuous_iff_seqContinuous.2 fun a z haz ↦ ?_
    exact tendsto_of_fut_eq h₀ (hθ x hx) (hθ z (hUc z z.2)) (a := fun n ↦ (a n : E₁.carrier)) (Eventually.of_forall fun n ↦ hU _ (a n).2)
      ((continuous_subtype_val.tendsto z).comp haz) (Eventually.of_forall fun n ↦ hθ _ (hUc _ (a n).2))
  have hval : IsMorOn (Flat.isom 2) (Minkowski 2) (⊤ : Opens U) (Subtype.val : U → E₁.carrier) :=
    isMorOn_corestrict_iff.1 (isMorOn_id (⊤ : Opens U))
  let W : Opens U := ⟨Subtype.val ⁻¹' (E₁.rangeOpens h₀ : Set E₁.carrier), (E₁.rangeOpens h₀).isOpen.preimage continuous_subtype_val⟩
  have hW : IsMorOn (Flat.isom 2) (Minkowski 2) W h := (hθ.isMorOn_range h₀).comp (hval.mono le_top) fun z hz ↦ hz
  have hreg : ∀ z : U, z ∈ Reg (Flat.isom 2) (Minkowski 2) U → z ∈ W := fun z hz ↦
    E₁.reg_subset_range ((hval.mem_reg_iff (x := z) trivial).1 hz)
  have hae : IsAEMorphism (Flat.isom 2) (Minkowski 2) h :=
    (isAEMorphismOf_iff (isMaximalAEAtlas_aeAtlas (Flat.isom 2) (Minkowski 2) E₂.carrier).1).2
      ⟨hcont, Reg (Flat.isom 2) (Minkowski 2) U, isPortly_reg _ _ _, isOpen_reg _ _ _, subset_rfl,
        fun z hz ↦ (hW.mem_reg_iff (hreg z hz)).1 hz, hcont.continuousOn, fun z hz e he e' he' hze hze' ↦ by
          obtain ⟨χ, hχ, hzχ, hev⟩ := hW z (hreg z hz)
          rw [hev.self_of_nhds] at hze'
          obtain ⟨a, ha⟩ := hχ.regularOn.exists_smul_eq z ⟨hzχ, hz⟩ e he e' he' hze hze'
          exact ⟨a, by filter_upwards [hev, ha] with y h1 h2; rw [h1, h2]⟩⟩
  have hmor := isMorOn_top_of_injective (massCovered_Ici.2 (massACovered_opens (massCovered_Ici.1 E₁.covered) U)) E₂.covered hae hinj
  intro z hz
  obtain ⟨χ, hχ, hzχ, hev⟩ := hmor ⟨z, hz⟩ trivial
  set c := U.openPartialHomeomorphSubtypeCoe ⟨⟨z, hz⟩⟩ with hc
  have hcA : IsAEChart (Flat.isom 2) (Minkowski 2) c := CupCapBTZCounterexample.isAEChart_subtypeCoe U ⟨⟨z, hz⟩⟩
  have hcs : ∀ a : U, a ∈ c.source := fun a ↦ by rw [hc, Opens.openPartialHomeomorphSubtypeCoe_source]; exact mem_univ a
  have hcv : ∀ a (ha : a ∈ U), c.symm a = ⟨a, ha⟩ := fun a ha ↦ c.left_inv (hcs ⟨a, ha⟩)
  have hzt : z ∈ c.target := c.map_source (hcs ⟨z, hz⟩)
  refine ⟨c.symm.trans χ, hcA.symm.trans hχ, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hzt, by rw [mem_preimage, hcv z hz]; exact hzχ⟩
  · have h1 := (c.symm.continuousAt hzt).tendsto
    rw [hcv z hz] at h1
    filter_upwards [h1.eventually hev, U.isOpen.mem_nhds hz] with a h2 h3
    rw [hcv a h3] at h2
    show θ a = χ (c.symm a)
    rw [hcv a h3]; exact h2

attribute [local instance] E0GX.singularGX

/-- A BTZ point has a chart into `E₀`. -/
theorem exists_chart_of_mem_sing {N : Type v} [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] {x : N}
    (hx : x ∈ SFALocal.sing N 0) : ∃ e : OpenPartialHomeomorph N E0, IsAEChart (Flat.isom 2) (Minkowski 2) e ∧ x ∈ e.source := by
  obtain ⟨o, ho, e, he, hxe, -⟩ := hx
  obtain rfl : o = none := SFALocal.angle_injective ho
  exact ⟨e, he, hxe⟩

/-- **Near a BTZ point `x` with a counterpart, all points have one.** -/
theorem exists_nhd_of_notMem_range (h₀ : IsMassSpacetime (Ici 0) C₀) (hθ : E₁.IsCounterpart E₂ θ) {x : E₁.carrier} (hx : x ∈ E₁.common E₂)
    (hxr : x ∉ range E₁.emb) : ∃ O : Opens E₁.carrier, x ∈ O ∧ (∀ z ∈ O, z ∈ E₁.common E₂) ∧ IsMorOn (Flat.isom 2) (Minkowski 2) O θ := by
  have hxs := E₁.isBTZ.5 hxr
  have hyr : θ x ∉ range E₂.emb := by
    rintro ⟨m, hm⟩
    refine hxr ⟨m, E₁.fut_injective ?_⟩
    rw [hθ x hx, ← hm, E₁.fut_emb h₀, E₂.fut_emb h₀]
  obtain ⟨e, he, hxe⟩ := exists_chart_of_mem_sing hxs
  obtain ⟨e', he', hye⟩ := exists_chart_of_mem_sing (E₂.isBTZ.5 hyr)
  have hsing : ∀ z ∈ e.source, z ∈ Sing (Flat.isom 2) (Minkowski 2) E₁.carrier ↔ e z ∈ E0.axis := fun z hz ↦ by
    have h1 := he.mem_reg_iff hz
    rw [show Reg (Flat.isom 2) (Minkowski 2) E0 = E0.axisᶜ from E0GX.reg_eq] at h1
    exact ⟨fun h ↦ by by_contra h2; exact h (h1.2 h2), fun h h2 ↦ h1.1 h2 h⟩
  set p : E0 := e x with hp
  have hpa : p ∈ E0.axis := (hsing x hxe).1 (SFALocal.sing_subset 0 hxs)
  have hp' : p = ((p.1, 0) : E0) := Prod.ext rfl hpa
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_target p (e.map_source hxe)
  -- the part of the chart after `x`
  let B : Opens E0 := ⟨Metric.ball p ε, Metric.isOpen_ball⟩
  let V : Opens E₁.carrier := ⟨e.source ∩ e ⁻¹' Metric.ball p ε, e.isOpen_inter_preimage Metric.isOpen_ball⟩
  let U : Opens E₁.carrier := ⟨e.source ∩ e ⁻¹' (Metric.ball p ε ∩ {w | p.1 < E0.fcoord w}),
    e.isOpen_inter_preimage (Metric.isOpen_ball.inter (isOpen_lt continuous_const E0.continuous_fcoord))⟩
  have hxV : x ∈ V := ⟨hxe, Metric.mem_ball_self hε⟩
  have himg : chartImage e V = B := by
    apply SetLike.coe_injective
    rw [coe_chartImage_of_le (U := V) (fun z (hz : z ∈ V) ↦ hz.1)]
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz.2
    · intro hw
      exact ⟨e.symm w, ⟨e.map_target (hball hw), by rw [mem_preimage, e.right_inv (hball hw)]; exact hw⟩, e.right_inv (hball hw)⟩
  have hiso : ChartIso E₁.causality E0.causality e := ((eq_atlasCausality_iff E₁.covered).1 E₁.causality_eq).2.1 none e he
  have hUJ : ∀ z ∈ U, E₁.causality.le ⊤ x z := fun z hz ↦ by
    -- the regular points first
    have hr : ∀ z' ∈ U, z' ∈ Reg (Flat.isom 2) (Minkowski 2) E₁.carrier → E₁.causality.le ⊤ x z' := fun z' hz' hzr ↦ by
      have h1 : e z' ∉ E0.axis := fun h ↦ (hsing z' hz'.1).2 h hzr
      have h2 : e z' ∈ E0.causality.Iplus B {p} := by
        rw [E0.Iplus_ball_axis hpa]; exact ⟨hz'.2.1, E0.rad_pos.2 h1, hz'.2.2⟩
      have h3 := (hiso V (fun z (hz : z ∈ V) ↦ hz.1) x hxV z' ⟨hz'.1, hz'.2.1⟩).2
      rw [himg] at h3
      exact E₁.causality.le_of_lt (E₁.causality.lt_mono le_top (h3.2 (Precausality.mem_Iplus_singleton.1 h2)))
    have hcl : z ∈ closure ((U : Set E₁.carrier) ∩ Reg (Flat.isom 2) (Minkowski 2) E₁.carrier) :=
      (isPortly_reg (Flat.isom 2) (Minkowski 2) E₁.carrier).dense.open_subset_closure_inter U.isOpen hz
    exact closure_minimal (fun z' hz' ↦ hr z' hz'.1 hz'.2) (E₁.isClosed_le.preimage (Continuous.prodMk_right x)) hcl
  have hmU := isMorOn_of_subset_Jplus h₀ hθ hx hUJ
  -- the BTZ line, run to the past
  let b : ℝ → E₁.carrier := fun t ↦ e.symm ((-t, 0) : E0)
  have hbt : ∀ t, -p.1 - ε < t → t < -p.1 + ε → ((-t, 0) : E0) ∈ Metric.ball p ε := fun t h1 h2 ↦ by
    rw [hp', Metric.mem_ball, Prod.dist_eq, dist_self, max_lt_iff, Real.dist_eq, abs_lt]
    exact ⟨⟨by simp only; linarith, by simp only; linarith⟩, hε⟩
  have hbc : ∀ t, -p.1 - ε < t → t < -p.1 + ε → ContinuousAt b t := fun t h1 h2 ↦
    ContinuousAt.comp (f := fun t : ℝ ↦ ((-t, 0) : E0)) (e.continuousAt_symm (hball (hbt t h1 h2))) (Continuous.continuousAt (by fun_prop))
  have hbx : b (-p.1) = x := by
    show e.symm ((- -p.1, 0) : E0) = x
    rw [neg_neg, ← hp']; exact e.left_inv hxe
  have hbp : Tendsto b (𝓝[<] (-p.1)) (𝓝 x) := by
    have h1 := (hbc (-p.1) (by linarith) (by linarith)).tendsto
    rw [hbx] at h1; exact h1.mono_left nhdsWithin_le_nhds
  have hbU : ∀ t ∈ Ioo (-p.1 - ε) (-p.1), b t ∈ U ∧ e (b t) = ((-t, 0) : E0) := fun t ht ↦ by
    have h1 := hbt t ht.1 (by linarith [ht.2])
    have h2 : e (b t) = ((-t, 0) : E0) := e.right_inv (hball h1)
    refine ⟨⟨e.map_target (hball h1), ?_⟩, h2⟩
    show e (b t) ∈ Metric.ball p ε ∩ {w | p.1 < E0.fcoord w}
    rw [h2]
    refine ⟨h1, ?_⟩
    show p.1 < E0.fcoord ((-t, 0) : E0)
    rw [E0.fcoord_of_axis rfl]; simp only; linarith [ht.2]
  have hbq : Tendsto (fun t ↦ θ (b t)) (𝓝[<] (-p.1)) (𝓝 (θ x)) := by
    refine tendsto_of_seq_tendsto fun s hs ↦ ?_
    have h1 : ∀ᶠ n in atTop, s n ∈ Ioo (-p.1 - ε) (-p.1) := hs.eventually (Ioo_mem_nhdsLT (by linarith))
    exact tendsto_of_fut_eq h₀ (hθ x hx) (hθ x hx) (h1.mono fun n hn ↦ hUJ _ (hbU _ hn).1) (hbp.comp hs)
      (h1.mono fun n hn ↦ hθ _ (exists_fut_eq_of_le h₀ (hθ x hx) (hUJ _ (hbU _ hn).1)))
  obtain ⟨t₂, ht₂, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 (hbq (e'.open_source.mem_nhds hye))
  set t₁ := max (-p.1 - ε) t₂
  have ht₁ : t₁ < -p.1 := max_lt (by linarith) ht₂
  have hin : ∀ t ∈ Ioo t₁ (-p.1), t ∈ Ioo (-p.1 - ε) (-p.1) := fun t ht ↦ ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩
  obtain ⟨χ, hχ, hxχ, heq⟩ := SingularRestart.exists_chart_of_sing (o := none) he he' hmU ht₁
    (fun t ht ↦ hbc t (hin t ht).1 (by linarith [ht.2]))
    (fun t ht ↦ ⟨(hbU t (hin t ht)).1, (hbU t (hin t ht)).1.1, hsub ⟨(le_max_right _ _).trans_lt ht.1, ht.2⟩⟩)
    (fun t ht ↦ (hsing _ (hbU t (hin t ht)).1.1).2 (by rw [(hbU t (hin t ht)).2]; exact rfl)) hxe hye hbp hbq
  -- a connected neighbourhood in the domain of `χ`
  obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 (e.symm.isOpen_inter_preimage χ.open_source) p
    ⟨e.map_source hxe, by rw [mem_preimage, e.left_inv hxe]; exact hxχ⟩
  let O : Opens E₁.carrier := ⟨e.source ∩ e ⁻¹' Metric.ball p δ, e.isOpen_inter_preimage Metric.isOpen_ball⟩
  have hOim : (O : Set E₁.carrier) = e.symm '' Metric.ball p δ := by
    ext z
    constructor
    · intro hz; exact ⟨e z, hz.2, e.left_inv hz.1⟩
    · rintro ⟨w, hw, rfl⟩
      have h1 : w ∈ e.target := (hδs hw).1
      exact ⟨e.map_target h1, by rw [mem_preimage, e.right_inv h1]; exact hw⟩
  have hOc : IsPreconnected (O : Set E₁.carrier) := by
    rw [hOim]
    exact (convex_ball p δ).isPreconnected.image _ (e.continuousOn_symm.mono fun w hw ↦ (hδs hw).1)
  have hOχ : ∀ z ∈ O, z ∈ χ.source := fun z hz ↦ by
    have h1 := (hδs hz.2).2
    rwa [mem_preimage, e.left_inv hz.1] at h1
  have hxO : x ∈ O := ⟨hxe, Metric.mem_ball_self hδ⟩
  let W : Opens E₁.carrier := O ⊓ ⟨Reg (Flat.isom 2) (Minkowski 2) E₁.carrier, isOpen_reg _ _ _⟩
  have hWc : IsPreconnected (W : Set E₁.carrier) := (isPortly_reg _ _ _).isPreconnected_inter O.isOpen hOc
  have hdense := (isPortly_reg (Flat.isom 2) (Minkowski 2) E₁.carrier).dense
  have hχθ : EqOn χ θ W := by
    obtain ⟨t, htO, ht⟩ := ((hbp.eventually (O.isOpen.mem_nhds hxO)).and (Ioo_mem_nhdsLT ht₁)).exists
    obtain ⟨T, hT, hTo, htT⟩ := _root_.mem_nhds_iff.1 (heq t ht)
    refine (hχ.isMorOn.mono (W' := W) fun z hz ↦ hOχ z hz.1).eqOn ((hθ.isMorOn_range h₀).mono (W' := W) fun z hz ↦ E₁.reg_subset_range hz.2) hWc
      (hTo.inter W.isOpen) inter_subset_right ?_ fun z hz ↦ hT hz.1
    obtain ⟨z, hz, hzr⟩ := hdense.inter_open_nonempty _ (hTo.inter O.isOpen) ⟨b t, htT, htO⟩
    exact ⟨z, hz.1, hz.2, hzr⟩
  -- `χ` sends each point of `O` to its counterpart
  have hcp : ∀ z ∈ O, E₁.fut z = E₂.fut (χ z) := fun z hz ↦ by
    obtain ⟨r, hr, hrz⟩ := mem_closure_iff_seq_limit.1 (hdense.open_subset_closure_inter O.isOpen hz)
    refine fut_eq_of_tendsto h₀.covered hrz ((χ.continuousAt (hOχ z hz)).tendsto.comp hrz) (Eventually.of_forall fun n ↦ ?_)
    obtain ⟨m, hm⟩ := E₁.reg_subset_range (hr n).2
    rw [comp_apply, hχθ (hr n), hθ _ (hm ▸ emb_mem_common h₀ m)]
  refine ⟨O, hxO, fun z hz ↦ ⟨_, hcp z hz⟩, (hχ.isMorOn.mono (W' := O) fun z hz ↦ hOχ z hz).congr fun z hz ↦ ?_⟩
  exact E₂.fut_injective ((hcp z hz).symm.trans (hθ z ⟨_, hcp z hz⟩))

/-- **The common part is open.** -/
theorem isOpen_common (h₀ : IsMassSpacetime (Ici 0) C₀) (E₁ : BTZExtension.{u, v} C₀) (E₂ : BTZExtension.{u, w} C₀) : IsOpen (E₁.common E₂) := by
  obtain ⟨θ, hθ⟩ := exists_isCounterpart h₀ E₁ E₂
  refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
  by_cases hxr : x ∈ range E₁.emb
  · refine mem_of_superset ((E₁.rangeOpens h₀).isOpen.mem_nhds hxr) ?_
    rintro _ ⟨m, rfl⟩; exact emb_mem_common h₀ m
  · obtain ⟨O, hxO, hO, -⟩ := exists_nhd_of_notMem_range h₀ hθ hx hxr
    exact mem_of_superset (O.isOpen.mem_nhds hxO) hO

/-- **The counterpart is a morphism on the common part.** -/
theorem isMorOn_counterpart (h₀ : IsMassSpacetime (Ici 0) C₀) (hθ : E₁.IsCounterpart E₂ θ) :
    IsMorOn (Flat.isom 2) (Minkowski 2) ⟨E₁.common E₂, isOpen_common h₀ E₁ E₂⟩ θ := fun x hx ↦ by
  by_cases hxr : x ∈ range E₁.emb
  · exact hθ.isMorOn_range h₀ x hxr
  · obtain ⟨O, hxO, -, hO⟩ := exists_nhd_of_notMem_range h₀ hθ hx hxr
    exact hO x hxO

end BTZExtension

end SingularCBG

end Causal
