import Causal.Remarks.SingularBTZMaximal
import Causal.Remarks.SingularBTZMaximal.Chains
import Causal.Remarks.BTZCauchyMaximal
import Causal.Remarks.SingularCBG.Examples

/-!
# The example of `BTZ_HAL_1.tex:1434`

Programme target `T-loc-singular-btz-cauchy-maximal` (layer 3). No label is marked.

> Let `M₀ = {τ < 0, r > 0}` be the past half tube in cylindrical coordinates of `E^{1,2}_0` and let `p = (τ = 0, r = 0)`. [...] Let `M₁` be
> its maximal Cauchy-extension, `M₂` the maximal BTZ-extension of `M₁` and `M₃` the maximal Cauchy-extension of `M₂`.
> `M₁ = Reg(E^{1,2}_0) ∖ J⁺(p)`, `M₂ = E^{1,2}_0 ∖ J⁺(p)`, `M₃ = E^{1,2}_0`.

* `exM₀`, `exM₁`, `exM₂`: the open sets; `exE₁`, `exE₂`, `exE₃`: `M₁` as a Cauchy extension of `M₀`, `M₂` as a BTZ-extension of `M₁`, `E₀` as
  a Cauchy extension of `M₂`, all by the inclusions.
* **`e0_example`**: `M₀` is a globally hyperbolic singular flat spacetime, `M₁` is its maximal Cauchy extension, `M₂` is BTZ-maximal, `E₀` is
  the maximal Cauchy extension of `M₂`; none of the three inclusions is onto. The maximalities are among all extensions, in any universe.
* `e0_isBTZMaximal`: so `E₀` is BTZ-maximal, by `cauchy_btz_cauchy`.

## The arguments

* `M₁` is a Cauchy extension of `M₀` (`isCauchySurfaceOn_exM₁`): an inextensible curve of `M₁` that stays in `{τ ≥ 0}` would have its past in
  a compact set of `M₁`, on which a Cauchy time function of `M₁` is bounded below.
* `M₁` is Cauchy-maximal (`Dev.surjective_of_cauchy`): a sequence of `M₁` that converges in `E₀` to a point of the axis, or of the boundary
  of `J⁺(p)`, has its vertical line, or its radial light ray, meet the Cauchy surface near that point, and not in a compact set of `M₁`.
* `M₂` is BTZ-maximal (`Dev.surjective_of_btz`), `E₀` is Cauchy-maximal.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace SingularRigid SingularGeneral SingularCBG

namespace SingularBTZExample

universe v

open SingularRowsSplitting

attribute [local instance] E0GX.singularGX

/-! ### The open sets -/

/-- `M₂ = E₀ ∖ J⁺(p) = {τ < r/2}`. -/
noncomputable def exM₂ : Opens E0 := ⟨{x | E0.fcoord x < 0}, isOpen_lt E0.continuous_fcoord continuous_const⟩

/-- `M₁ = Reg(E₀) ∖ J⁺(p)`. -/
noncomputable def exM₁ : Opens E0 := exM₂ ⊓ ⟨E0.axisᶜ, E0.isClosed_axis.isOpen_compl⟩

/-- `M₀ = {τ < 0, r > 0}`. -/
noncomputable def exM₀ : Opens E0 := ⟨{x | x.1 < 0}, isOpen_lt continuous_fst continuous_const⟩ ⊓ ⟨E0.axisᶜ, E0.isClosed_axis.isOpen_compl⟩

/-- `M₂` is `E₀ ∖ J⁺(p)`, for `p = (0, 0)`. -/
theorem coe_exM₂ : (exM₂ : Set E0) = (E0.causality.Jplus ⊤ {((0 : ℝ), (0 : ℂ))})ᶜ := by
  rw [E0.Jplus_axis rfl]
  ext x
  exact (not_le (a := (0 : ℝ)) (b := E0.fcoord x)).symm

theorem exM₀_le : exM₀ ≤ exM₁ := fun x hx ↦ ⟨by
  have h1 : x.1 < 0 := hx.1
  have h2 := E0.rad_nonneg x
  show x.1 - E0.rad x / 2 < 0
  linarith, hx.2⟩

theorem exM₁_le : exM₁ ≤ exM₂ := inf_le_left

theorem isPreconnected_exM₂ : IsPreconnected (exM₂ : Set E0) := by
  have h : (exM₂ : Set E0) = (fun x : E0 ↦ ((x.1 + ‖x.2‖ / 2, x.2) : E0)) '' (Iio 0 ×ˢ univ) := by
    ext x
    constructor
    · intro hx
      exact ⟨(x.1 - ‖x.2‖ / 2, x.2), ⟨hx, trivial⟩, Prod.ext (sub_add_cancel _ _) rfl⟩
    · rintro ⟨y, ⟨hy, -⟩, rfl⟩
      show y.1 + ‖y.2‖ / 2 - ‖y.2‖ / 2 < 0
      rw [add_sub_cancel_right]; exact hy
  rw [h]
  exact (isPreconnected_Iio.prod isPreconnected_univ).image _ (by fun_prop)

theorem isPreconnected_exM₁ : IsPreconnected (exM₁ : Set E0) :=
  E0GX.isPortly_compl_axis.isPreconnected_inter exM₂.isOpen isPreconnected_exM₂

theorem isPreconnected_exM₀ : IsPreconnected (exM₀ : Set E0) := by
  refine E0GX.isPortly_compl_axis.isPreconnected_inter (isOpen_lt continuous_fst continuous_const) ?_
  have h : {x : E0 | x.1 < 0} = Iio 0 ×ˢ univ := by ext x; simp
  show IsPreconnected {x : E0 | x.1 < 0}
  rw [h]
  exact isPreconnected_Iio.prod isPreconnected_univ

theorem mem_exM₀ : (((-1 : ℝ), (1 : ℂ)) : E0) ∈ exM₀ := ⟨by show (-1 : ℝ) < 0; norm_num, one_ne_zero⟩

instance : ConnectedSpace exM₀ := isConnected_iff_connectedSpace.1 ⟨⟨_, mem_exM₀⟩, isPreconnected_exM₀⟩
instance : ConnectedSpace exM₁ := isConnected_iff_connectedSpace.1 ⟨⟨_, exM₀_le mem_exM₀⟩, isPreconnected_exM₁⟩
instance : ConnectedSpace exM₂ := isConnected_iff_connectedSpace.1 ⟨⟨_, exM₁_le (exM₀_le mem_exM₀)⟩, isPreconnected_exM₂⟩

theorem convex_exM₂ : E0.causality.CausallyConvexIn (exM₂ : Set E0) ⊤ := ⟨fun _ _ ↦ trivial, fun _ _ _ hb _ hz ↦
  (E0.calculus_le (Causality.mem_diamond.1 hz).2).2.2.2.2.1.trans_lt hb⟩

theorem convex_exM₁ : E0.causality.CausallyConvexIn (exM₁ : Set E0) ⊤ := ⟨fun _ _ ↦ trivial, fun a ha b hb _ hz ↦
  ⟨convex_exM₂.2 a ha.1 b hb.1 hz, BTZCauchyMaximalExample.offAxis_of_le ha.2 (Causality.mem_diamond.1 hz).1⟩⟩

theorem convex_exM₀ : E0.causality.CausallyConvexIn (exM₀ : Set E0) ⊤ := ⟨fun _ _ ↦ trivial, fun _ ha _ hb _ hz ↦
  ⟨(E0.calculus_le (Causality.mem_diamond.1 hz).2).2.2.1.trans_lt hb.1,
    BTZCauchyMaximalExample.offAxis_of_le ha.2 (Causality.mem_diamond.1 hz).1⟩⟩

/-! ### They are globally hyperbolic `E₀`-spacetimes -/

theorem space_zero (V : Opens E0) [ConnectedSpace V] : IsMassSpacetime {0} (GluedCausality.onOpen E0.causality V) :=
  SingularGeneral.isMassSpacetime_e0.1.onOpen V

theorem space (V : Opens E0) [ConnectedSpace V] : IsMassSpacetime (Ici 0) (GluedCausality.onOpen E0.causality V) :=
  isMassSpacetime_e0.onOpen V

theorem gh {V : Opens E0} (hV : E0.causality.CausallyConvexIn (V : Set E0) ⊤) : E0.causality.GloballyHyperbolicOn V :=
  Causality.GloballyHyperbolicOn.of_causallyConvexIn E0.causallyArcConnected E0.globallyHyperbolic hV

theorem gh' {V : Opens E0} (hV : E0.causality.CausallyConvexIn (V : Set E0) ⊤) :
    (GluedCausality.onOpen E0.causality V).GloballyHyperbolic := Causality.globallyHyperbolic_toSubtype (gh hV)

theorem onOpen_le {V : Opens E0} {x y : V} : (GluedCausality.onOpen E0.causality V).le ⊤ x y ↔ E0.causality.le V x y := by
  have h : imageOpens (⊤ : Opens V) = V := by
    apply SetLike.coe_injective
    show (Subtype.val : V → E0) '' ((⊤ : Opens V) : Set V) = V
    rw [Opens.coe_top, image_univ, Subtype.range_coe]
  show E0.causality.le (imageOpens ⊤) x y ↔ _
  rw [h]

theorem dev_opens {V : Opens E0} [ConnectedSpace V] (hV : E0.causality.CausallyConvexIn (V : Set E0) ⊤) :
    Dev (GluedCausality.onOpen E0.causality V) (Subtype.val : V → E0) where
  space := space V
  mor := isAEMorphism_opensSingular_val V
  inj := Subtype.val_injective
  reflect x y hxy := onOpen_le.2 (Causality.le_of_causallyConvexIn_of_le E0.causallyArcConnected hV subset_rfl le_top x.2 y.2 hxy)

theorem dev_id : Dev E0.causality (id : E0 → E0) := ⟨isMassSpacetime_e0, isAEMorphism_id, injective_id, fun _ _ h ↦ h⟩

/-! ### `M₁` is a Cauchy extension of `M₀` -/

/-- A Cauchy surface of `M₀` is one of `M₁`. -/
theorem isCauchySurfaceOn_exM₁ {S : Set E0} (hSM : S ⊆ exM₀) (hS : E0.causality.IsCauchySurfaceOn exM₀ S) :
    E0.causality.IsCauchySurfaceOn exM₁ S := by
  have hanti : ∀ ⦃x y : E0⦄, E0.causality.le exM₁ x y → E0.causality.le exM₁ y x → x = y := fun _ _ h1 h2 ↦
    E0.isCausal (E0.causality.le_mono le_top h1) (E0.causality.le_mono le_top h2)
  -- every inextensible curve of `M₁` meets `M₀`
  have hmeet : ∀ (I : Set ℝ) (c : ℝ → E0), E0.causality.Inextensible exM₁ I c → ∃ t ∈ I, c t ∈ exM₀ := by
    intro I c hc
    by_contra hno
    push Not at hno
    have hτ : ∀ t ∈ I, 0 ≤ (c t).1 := fun t ht ↦ not_lt.1 fun h ↦ hno t ht ⟨h, (hc.1.mem ht).2⟩
    obtain ⟨T, hT, hTs, hTl, -, -⟩ := SingularCBG.exists_time (space exM₁) (gh' convex_exM₁)
    obtain ⟨t₀, ht₀⟩ := hc.1.nonempty
    set x := c t₀ with hx
    have hxM := hc.1.mem ht₀
    have hf : E0.fcoord x < 0 := hxM.1
    let K : Set E0 := {q | 0 ≤ q.1 ∧ q.1 ≤ x.1 ∧ E0.fcoord q ≤ E0.fcoord x ∧ E0.rad q ≤ E0.rad x}
    have hKM : K ⊆ exM₁ := fun q hq ↦ ⟨hq.2.2.1.trans_lt hf, fun hqa ↦ by
      have h1 := hq.2.2.1
      rw [E0.fcoord_of_axis hqa] at h1
      linarith [hq.1]⟩
    have hKc : IsCompact K := by
      refine (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) (E0.rad x))).of_isClosed_subset (s := Icc 0 x.1 ×ˢ Metric.closedBall (0 : ℂ) (E0.rad x))
        ?_ fun q hq ↦ ⟨⟨hq.1, hq.2.1⟩, mem_closedBall_zero_iff.2 hq.2.2.2⟩
      exact (isClosed_le continuous_const continuous_fst).inter ((isClosed_le continuous_fst continuous_const).inter
        ((isClosed_le E0.continuous_fcoord continuous_const).inter (isClosed_le E0.continuous_rad continuous_const)))
    have hKc' : IsCompact (Subtype.val ⁻¹' K : Set exM₁) :=
      (IsInducing.subtypeVal.isCompact_preimage_iff (by rw [Subtype.range_coe]; exact hKM)).2 hKc
    have hxK : (⟨x, hxM⟩ : exM₁) ∈ (Subtype.val ⁻¹' K : Set exM₁) := ⟨hτ t₀ ht₀, le_rfl, le_rfl, le_rfl⟩
    obtain ⟨q, -, hq⟩ := hKc'.exists_isMinOn ⟨_, hxK⟩ hT.continuousOn
    have hl := isCauchySurfaceOn_range (space exM₁) isMassSpacetime_e0 (isAEMorphism_opensSingular_val exM₁) Subtype.val_injective
      (hTl (T q - 1)) (U := exM₁) Subtype.range_coe.symm
    obtain ⟨_, ⟨⟨u, hu, rfl⟩, ⟨y, hy, hyu⟩⟩, -⟩ := hl I c hc
    have hTy : T y = T q - 1 := hy
    have hTx : T q ≤ T ⟨x, hxM⟩ := hq hxK
    rcases le_total u t₀ with hut | hut
    · have h1 : E0.causality.le ⊤ y x := by rw [hyu]; exact E0.causality.le_mono le_top (hc.1.le_of_le hu ht₀ hut)
      have h2 := E0.calculus_le h1
      have h3 : T q ≤ T y := hq (show y ∈ (Subtype.val ⁻¹' K : Set exM₁) from
        ⟨by show 0 ≤ (y : E0).1; rw [hyu]; exact hτ u hu, h2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.1⟩)
      linarith
    · have h1 : (GluedCausality.onOpen E0.causality exM₁).le ⊤ ⟨x, hxM⟩ y := onOpen_le.2 (by
        show E0.causality.le exM₁ x y
        rw [hyu]; exact hc.1.le_of_le ht₀ hu hut)
      rcases eq_or_ne (⟨x, hxM⟩ : exM₁) y with h2 | h2
      · rw [h2] at hTx; linarith
      · linarith [hTs _ _ h1 h2]
  refine Causality.isCauchySurfaceOn_of_meets_of_isAcausalOn (fun I c hc ↦ ?_) fun x hx y hy hxy ↦ ?_
  · obtain ⟨t₀, ht₀, h0⟩ := hmeet I c hc
    obtain ⟨_, ⟨⟨τ, hτ, rfl⟩, hτS⟩, -⟩ := hS _ c (Causality.inextensible_ordConnectedComponent_of_le hanti exM₀_le hc ht₀ h0)
    exact ⟨c τ, ⟨τ, (ordConnectedComponent_subset hτ).1, rfl⟩, hτS⟩
  · exact hS.eq_of_le_of_t1_secondCountable (E0.causallyArcConnected.mono le_top) hx hy
      (Causality.le_of_causallyConvexIn_of_le E0.causallyArcConnected convex_exM₀ subset_rfl le_top (hSM hx) (hSM hy)
        (E0.causality.le_mono le_top hxy))

theorem exists_cauchy_exM₀ : ∃ S : Set exM₀, (GluedCausality.onOpen E0.causality exM₀).IsCauchySurface S ∧
    E0.causality.IsCauchySurfaceOn exM₁ (Subtype.val '' S) := by
  obtain ⟨S, hSM, hS⟩ := BTZCauchyMaximalExample.exists_isCauchySurfaceOn convex_exM₀ ⟨⟨_, mem_exM₀⟩⟩
  refine ⟨Subtype.val ⁻¹' S, hS.toSubtype, ?_⟩
  rw [SingularRowsCauchyExt.image_val_preimage hSM]
  exact isCauchySurfaceOn_exM₁ hSM hS

/-! ### The three extensions -/

/-- `M₁` as a Cauchy extension of `M₀`. -/
noncomputable def exE₁ : CauchyExtension.{0, 0} (GluedCausality.onOpen E0.causality exM₀) :=
  openCauchyExtension (space exM₀) (gh' convex_exM₀) isMassSpacetime_e0 (isAEMorphism_opensSingular_val exM₀) Subtype.val_injective
    exists_cauchy_exM₀.choose_spec.1 exM₁ (fun x ↦ exM₀_le x.2) isPreconnected_exM₁ (gh convex_exM₁) exists_cauchy_exM₀.choose_spec.2

/-- `M₂` as a BTZ-extension of `M₁`. -/
noncomputable def exE₂ : BTZExtension.{0, 0} exE₁.causality :=
  openBTZExtension (M := exM₁) (space exM₁) (gh' convex_exM₁) isMassSpacetime_e0 (isAEMorphism_opensSingular_val exM₁) Subtype.val_injective
    exM₂ (fun x ↦ exM₁_le x.2) isPreconnected_exM₂ (gh convex_exM₂) fun y hy hy' ↦ by
      rw [SFALocal.nonvacuous_e0.2.2.1]
      by_contra h
      exact hy' ⟨⟨y, hy, h⟩, rfl⟩

theorem exists_cauchy_exM₂ : ∃ S : Set exM₂, (GluedCausality.onOpen E0.causality exM₂).IsCauchySurface S ∧
    E0.causality.IsCauchySurface (Subtype.val '' S) := by
  obtain ⟨S₁, S₂, h, -⟩ := BTZCauchyMaximalExample.e0_maximal (p := ((0 : ℝ), (0 : ℂ))) rfl
  have he : BTZCauchyMaximalExample.farFrom ((0 : ℝ), (0 : ℂ)) = exM₂ := SetLike.coe_injective coe_exM₂.symm
  have h2 := h.cauchy₂
  have h3 := h.sub₂
  rw [he] at h2 h3
  refine ⟨Subtype.val ⁻¹' S₂, h2.toSubtype, ?_⟩
  rw [SingularRowsCauchyExt.image_val_preimage h3]
  exact h.cauchy₃

/-- `E₀` as a Cauchy extension of `M₂`. -/
noncomputable def exE₃ : CauchyExtension.{0, 0} exE₂.causality where
  carrier := E0
  covered := massCovered_e0
  causality := E0.causality
  causality_eq := isMassSpacetime_e0.causality_eq
  emb := (Subtype.val : exM₂ → E0)
  isCauchy := ⟨gh' convex_exM₂, E0.globallyHyperbolic, isAEMorphism_opensSingular_val exM₂, Subtype.val_injective, exists_cauchy_exM₂⟩

/-! ### Their maximalities -/

theorem down {a : E0} {t : ℝ} (ht : 0 ≤ t) (ha : a ∈ exM₂) : tauFlow (-t) a ∈ exM₂ := by
  have h1 : a.1 - E0.rad a / 2 < 0 := ha
  show a.1 + -t - E0.rad a / 2 < 0
  linarith

theorem exists_big (r : ℝ) : ∃ a ∈ exM₁, r < E0.rad a := by
  have h1 : E0.rad (((-1 : ℝ), ((|r| + 1 : ℝ) : ℂ)) : E0) = |r| + 1 := by
    show ‖((|r| + 1 : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨((-1 : ℝ), ((|r| + 1 : ℝ) : ℂ)), ⟨?_, fun h ↦ ?_⟩, by rw [h1]; linarith [le_abs_self r]⟩
  · show (-1 : ℝ) - E0.rad _ / 2 < 0
    rw [h1]; linarith [abs_nonneg r]
  · rw [E0.rad_eq_zero.2 h] at h1; linarith [abs_nonneg r]

/-- **`M₂` is BTZ-maximal.** -/
theorem isBTZMaximal_exM₂ : IsBTZMaximalIn.{0, v} (Ici 0) (GluedCausality.onOpen E0.causality exM₂) := fun E _ ↦ by
  have hd := dev_opens convex_exM₂
  refine hd.surjective_of_btz ?_ (fun r ↦ ?_) (fun x w hx hw ↦ ?_) E (E.massCovered (space_zero exM₂).covered rfl)
  · rintro _ ⟨a, rfl⟩ t ht
    exact ⟨⟨_, down ht a.2⟩, rfl⟩
  · obtain ⟨a, ha, hr⟩ := exists_big r
    exact ⟨a, ⟨⟨a, exM₁_le ha⟩, rfl⟩, hr⟩
  · refine ⟨⟨w, ?_⟩, rfl⟩
    have h1 : E0.fcoord w ≤ E0.fcoord (x 0) := le_of_tendsto ((E0.continuous_fcoord.tendsto w).comp hw)
      (Eventually.of_forall fun n ↦ (E0.calculus_le (hd.le (hx 0 n n.zero_le))).2.2.2.2.1)
    exact h1.trans_lt (x 0).2

/-- **`E₀` is Cauchy-maximal.** -/
theorem isCauchyMaximal_e0 : IsCauchyMaximalIn.{0, v} (Ici 0) E0.causality := fun E _ ↦
  dev_id.surjective_of_cauchy (fun a _ t _ ↦ ⟨_, rfl⟩) (fun r ↦ by obtain ⟨a, -, hr⟩ := exists_big r; exact ⟨a, ⟨a, rfl⟩, hr⟩)
    (Or.inr fun s _ ↦ ⟨_, rfl⟩) (fun _ _ _ w _ _ _ _ _ _ ↦ ⟨w, rfl⟩) (fun _ _ _ w _ _ _ _ _ _ ↦ ⟨w, rfl⟩) E
    (E.massCovered SingularGeneral.isMassSpacetime_e0.1)

/-- **The radial light ray of a point of `M₁` after a Cauchy surface meets it**, at a point with the same `τ - r/2`. -/
theorem exists_radial {S : Set exM₁} (hS : (GluedCausality.onOpen E0.causality exM₁).IsCauchySurface S) {x : exM₁}
    (hx : x ∈ (GluedCausality.onOpen E0.causality exM₁).Jplus ⊤ S) :
    ∃ s ∈ S, (GluedCausality.onOpen E0.causality exM₁).le ⊤ s x ∧ E0.fcoord s = E0.fcoord x := by
  set θ := Complex.arg (x : E0).2
  set r := E0.rad x
  have hr : 0 < r := E0.rad_pos.2 x.2.2
  let c : ℝ → E0 := fun t ↦ (E0.fcoord x + t / 2, (t : ℂ) * Complex.exp (θ * Complex.I))
  have hcr : ∀ t, 0 ≤ t → E0.rad (c t) = t := fun t ht ↦ BPrimeE0.norm_polarC ht θ
  have hcf : ∀ t, 0 ≤ t → E0.fcoord (c t) = E0.fcoord x := fun t ht ↦ by
    show E0.fcoord x + t / 2 - E0.rad (c t) / 2 = _
    rw [hcr t ht]; ring
  have hcp : ∀ t, 0 ≤ t → E0.Polar (c t) θ := fun t ht ↦ by
    show (t : ℂ) * Complex.exp (θ * Complex.I) = (E0.rad (c t) : ℂ) * _
    rw [hcr t ht]
  have hcx : c r = x := Prod.ext (by show E0.fcoord x + r / 2 = _; unfold E0.fcoord; ring) (Complex.norm_mul_exp_arg_mul_I _)
  have hcc : Continuous c := by fun_prop
  have hle : ∀ s t, 0 ≤ s → s ≤ t → E0.Le (c s) (c t) := fun s t hs hst ↦ by
    refine E0.le_iff_closed.2 ⟨θ, θ, hcp s hs, hcp t (hs.trans hst), ?_⟩
    rw [hcr s hs, hcr t (hs.trans hst)]
    refine ⟨by show E0.fcoord x + s / 2 ≤ E0.fcoord x + t / 2; linarith, hst, ?_⟩
    show s * t * (θ - θ) ^ 2 ≤ (t - s) * (2 * (E0.fcoord x + t / 2 - (E0.fcoord x + s / 2)) - (t - s))
    rw [sub_self]; ring_nf; exact le_rfl
  have hcurve : E0.causality.CausalCurveOn ⊤ c 0 r := E0.curveOn_cle (E0.curveOn_of_continuousOn hcc.continuousOn (fun _ _ ↦ trivial)
    fun s hs t _ hst ↦ hle s t hs.1 hst.le)
  have hcM : ∀ t ∈ Ioc 0 r, c t ∈ exM₁ := fun t ht ↦ ⟨by show E0.fcoord (c t) < 0; rw [hcf t ht.1.le]; exact x.2.1,
    E0.rad_pos.1 (by rw [hcr t ht.1.le]; exact ht.1)⟩
  have hc0 : c 0 ∉ exM₁ := fun h ↦ h.2 (E0.rad_eq_zero.1 (hcr 0 le_rfl))
  have hSV := isCauchySurfaceOn_range (space exM₁) isMassSpacetime_e0 (isAEMorphism_opensSingular_val exM₁) Subtype.val_injective
    hS (U := exM₁) Subtype.range_coe.symm
  obtain ⟨σ, hσ, hσx⟩ := hx
  obtain ⟨t, ht, s, hs, hst⟩ := (Causality.pastInextensible_Ioc hr hcurve hcM hc0).exists_mem_of_mem_Jplus hSV
    (E0.causallyArcConnected.mono le_top)
    (fun _ _ h1 h2 ↦ E0.isCausal (E0.causality.le_mono le_top h1) (E0.causality.le_mono le_top h2))
    ⟨r, ⟨hr, le_rfl⟩, σ, ⟨σ, hσ, rfl⟩, by rw [hcx]; exact onOpen_le.1 hσx⟩
  refine ⟨s, hs, (dev_opens convex_exM₁).reflect _ _ ?_, by rw [hst]; exact hcf t ht.1.le⟩
  rw [hst, ← hcx]
  exact E0.le_top_iff.2 (hle t r ht.1.le ht.2)

/-- **`M₁` is Cauchy-maximal.** -/
theorem isCauchyMaximal_exM₁ : IsCauchyMaximalIn.{0, v} (Ici 0) (GluedCausality.onOpen E0.causality exM₁) := fun E _ ↦ by
  have hd := dev_opens convex_exM₁
  have hac := fun {S : Set exM₁} (hS : (GluedCausality.onOpen E0.causality exM₁).IsCauchySurface S) ↦
    hS.isAcausal_of_t1_secondCountable (space exM₁).singularFlatSpacetime.causallyArcConnected
  refine hd.surjective_of_cauchy ?_ (fun r ↦ ?_) (Or.inl ⟨0, ?_⟩) (fun S Q x w hS hQ hx hxS hxQ hw ↦ ?_)
    (fun S Q x w hS hQ hx hxS hxQ hw ↦ ?_) E (E.massCovered (space_zero exM₁))
  · rintro _ ⟨a, rfl⟩ t ht
    exact ⟨⟨_, down ht a.2.1, a.2.2⟩, rfl⟩
  · obtain ⟨a, ha, hr⟩ := exists_big r
    exact ⟨a, ⟨⟨a, ha⟩, rfl⟩, hr⟩
  · rintro _ ⟨a, rfl⟩
    exact a.2.1
  · -- decreasing
    have hs : ∀ n, ∃ s ∈ Q, E0.rad s = E0.rad (x n) := fun n ↦ by
      obtain ⟨s, hs, hr, hc⟩ := hd.exists_vertical hS (x n)
      refine ⟨s, hxQ s hs n ?_, hr⟩
      rcases hc with hc | hc
      · exact hc
      · obtain ⟨σ, hσ, h1⟩ := hxS n
        exact (hac hS s hs σ hσ ((GluedCausality.onOpen E0.causality exM₁).le_trans hc h1)).symm ▸ h1
    obtain ⟨s₀, hs₀, -⟩ := hs 0
    obtain ⟨q, -, hq⟩ := hQ.exists_isMinOn ⟨s₀, hs₀⟩ (E0.continuous_rad.comp continuous_subtype_val).continuousOn
    have hw1 : E0.rad q ≤ E0.rad w := ge_of_tendsto ((E0.continuous_rad.tendsto w).comp hw) (Eventually.of_forall fun n ↦ by
      obtain ⟨s, hs, hr⟩ := hs n
      have h1 : E0.rad q ≤ E0.rad s := hq hs
      rw [hr] at h1; exact h1)
    have hw2 : E0.fcoord w ≤ E0.fcoord (x 0) := le_of_tendsto ((E0.continuous_fcoord.tendsto w).comp hw)
      (Eventually.of_forall fun n ↦ (E0.calculus_le (hd.le (hx 0 n n.zero_le))).2.2.2.2.1)
    exact ⟨⟨w, hw2.trans_lt (x 0).2.1, E0.rad_pos.1 ((E0.rad_pos.2 q.2.2).trans_le hw1)⟩, rfl⟩
  · -- increasing
    have hs : ∀ n, ∃ s ∈ Q, E0.fcoord s = E0.fcoord (x n) := fun n ↦ by
      obtain ⟨s, hs, hc, hf⟩ := exists_radial hS (hxS n)
      exact ⟨s, hxQ s hs n hc, hf⟩
    obtain ⟨s₀, hs₀, -⟩ := hs 0
    obtain ⟨q, -, hq⟩ := hQ.exists_isMaxOn ⟨s₀, hs₀⟩ (E0.continuous_fcoord.comp continuous_subtype_val).continuousOn
    have hw1 : E0.fcoord w ≤ E0.fcoord q := le_of_tendsto ((E0.continuous_fcoord.tendsto w).comp hw) (Eventually.of_forall fun n ↦ by
      obtain ⟨s, hs, hf⟩ := hs n
      have h1 : E0.fcoord s ≤ E0.fcoord q := hq hs
      rw [hf] at h1; exact h1)
    have hw2 : E0.rad (x 0) ≤ E0.rad w := ge_of_tendsto ((E0.continuous_rad.tendsto w).comp hw)
      (Eventually.of_forall fun n ↦ (E0.calculus_le (hd.le (hx 0 n n.zero_le))).2.2.2.1)
    exact ⟨⟨w, hw1.trans_lt q.2.1, E0.rad_pos.1 ((E0.rad_pos.2 (x 0).2.2).trans_le hw2)⟩, rfl⟩

/-- **The example of `BTZ_HAL_1.tex:1434`**: `M₁` is the maximal Cauchy extension of `M₀`, `M₂` a BTZ-maximal BTZ-extension of `M₁`, `E₀` the
maximal Cauchy extension of `M₂`; no inclusion is onto. -/
theorem e0_example : IsMassSpacetime (Ici 0) (GluedCausality.onOpen E0.causality exM₀) ∧ (GluedCausality.onOpen E0.causality exM₀).GloballyHyperbolic ∧
    (exE₁.IsMaximal.{0, 0, v} ∧ ¬ Surjective exE₁.emb) ∧
    ((∀ F : BTZExtension.{0, v} exE₂.causality, Surjective F.emb) ∧ ¬ Surjective exE₂.emb) ∧
    exE₃.IsMaximal.{0, 0, v} ∧ ¬ Surjective exE₃.emb := by
  refine ⟨space exM₀, gh' convex_exM₀, ⟨(exE₁.isMaximal_iff_isCauchyMaximalIn (space exM₀)).2 isCauchyMaximal_exM₁, fun h ↦ ?_⟩,
    ⟨fun F ↦ isBTZMaximal_exM₂ F F.covered, fun h ↦ ?_⟩, (exE₃.isMaximal_iff_isCauchyMaximalIn (space exM₂)).2 isCauchyMaximal_e0, fun h ↦ ?_⟩
  · -- `(0, 1)` is in `M₁`, not in `M₀`
    have h1 : (((0 : ℝ), (1 : ℂ)) : E0) ∈ exM₁ := ⟨by
      show (0 : ℝ) - ‖(1 : ℂ)‖ / 2 < 0
      rw [norm_one]; norm_num, one_ne_zero⟩
    obtain ⟨x, hx⟩ := h (⟨_, h1⟩ : exM₁)
    have h2 : ((show exM₀ from x : exM₀) : E0) = ((0 : ℝ), (1 : ℂ)) := congrArg Subtype.val hx
    have h3 : ((show exM₀ from x : exM₀) : E0).1 < 0 := (show exM₀ from x).2.1
    rw [h2] at h3
    exact lt_irrefl _ h3
  · have h1 : (((-1 : ℝ), (0 : ℂ)) : E0) ∈ exM₂ := by
      show (-1 : ℝ) - ‖(0 : ℂ)‖ / 2 < 0
      rw [norm_zero]; norm_num
    obtain ⟨x, hx⟩ := h (⟨_, h1⟩ : exM₂)
    have h2 : ((show exM₁ from x : exM₁) : E0) = ((-1 : ℝ), (0 : ℂ)) := congrArg Subtype.val hx
    exact (show exM₁ from x).2.2 (by rw [h2]; exact rfl)
  · obtain ⟨x, hx⟩ := h (((0 : ℝ), (0 : ℂ)) : E0)
    have h1 : E0.fcoord ((show exM₂ from x : exM₂) : E0) < 0 := (show exM₂ from x).2
    have h2 : ((show exM₂ from x : exM₂) : E0) = ((0 : ℝ), (0 : ℂ)) := hx
    rw [h2, E0.fcoord_of_axis rfl] at h1
    exact lt_irrefl _ h1

/-- **`E₀` is BTZ-maximal**, by the theorem at this example. -/
theorem e0_isBTZMaximal (F : BTZExtension.{0, v} E0.causality) : Surjective F.emb := by
  obtain ⟨h0, -, ⟨h1, -⟩, ⟨h2, -⟩, h3, -⟩ := e0_example.{0}
  exact (cauchy_btz_cauchy h0 exE₁ h1 exE₂ h2 exE₃ h3).2 F

end SingularBTZExample

end Causal
