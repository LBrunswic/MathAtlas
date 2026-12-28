import Causal.CauchySliceCausal
import Causal.GXStructure

/-!
# Boxes over a disc, and a locally constant isometry along a line

ETT programme, layer 1 (T-loc-singular-restart): no model, no metric on `M`. **No label is marked.** Two steps of the
restart which use of the models only that the vertical lines of a chart into `ℝ × F` are causal.

* `VertCausal C κ`: in the chart `κ : M ⇀ ℝ × F` the vertical segments go to the future.
* `exists_line`: just below a point `p` with `J⁻(p) ∩ J⁺(S) ⊆ U ∪ {p}`, the vertical line of `κ` through `p` is in `U`, strictly
  above `S`.
* `exists_box`: every neighbourhood of `p` contains an open `O ∋ p` such that `O ∩ U ∩ A` is connected, `A` the open future set
  of the points strictly above `S`: from each of its points one goes down the vertical line to a disc inside `U ∩ A`. The box
  is over that disc, so nothing of it is below `A`; that one stays in `U` is the causal convexity of `U`.
* `exists_const_along`: a map which near each point of a segment is read by one element of a group acting rigidly is read by
  the same element along the segment.
* `vertCausal_of_chartIso`, `VertCausal.rev`: vertical lines read in an isomorphism chart of causalities, and upside down for the
  dual causality.

## SCOPE (disclosed)

* `VertCausal` is the hypothesis; it is proved for flat charts and for the charts into the models `E_κ`, `κ ≥ 0`, in
  `Causal.Remarks.SingularRestart.Germ` (`chartsVert`, `chartsVert_dual`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter TopologicalSpace Metric

namespace VerticalBox

section Vertical

variable {M : Type*} [TopologicalSpace M] {F : Type*} [NormedAddCommGroup F]

/-- In the chart `κ` the vertical segments go to the future. -/
def VertCausal (C : Causality M) (κ : OpenPartialHomeomorph M (ℝ × F)) : Prop :=
  ∀ (z : F) (a b : ℝ), a ≤ b → (∀ s ∈ Icc a b, (s, z) ∈ κ.target) → C.le ⊤ (κ.symm (a, z)) (κ.symm (b, z))

variable {C : Causality M} {κ : OpenPartialHomeomorph M (ℝ × F)} {p : M}

/-- A neighbourhood of `κ p` contains a product. -/
theorem exists_prod_subset {O : Set M} (hp : p ∈ κ.source) (hO : O ∈ 𝓝 p) :
    ∃ ε > 0, ∀ s z, |s - (κ p).1| < ε → dist z (κ p).2 < ε → (s, z) ∈ κ.target ∧ κ.symm (s, z) ∈ O := by
  have h1 : κ.target ∩ κ.symm ⁻¹' O ∈ 𝓝 (κ p) := inter_mem (κ.open_target.mem_nhds (κ.map_source hp))
    ((κ.continuousAt_symm (κ.map_source hp)).preimage_mem_nhds (by rwa [κ.left_inv hp]))
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 h1
  exact ⟨ε, hε, fun s z hs hz => hsub (by
    rw [mem_ball, Prod.dist_eq, Real.dist_eq]; exact max_lt hs hz)⟩

/-- **The vertical line below `p` is in `U ∩ A`.** `A` is an open set with `A ∩ J⁻(p) ⊆ U ∪ {p}`. -/
theorem exists_line (hV : VertCausal C κ) (hp : p ∈ κ.source) {U A : Set M} (hA : IsOpen A) (hpA : p ∈ A)
    (hsp : ∀ x ∈ A, C.le ⊤ x p → x ∈ U ∪ {p}) {O : Set M} (hO : O ∈ 𝓝 p) :
    ∃ t₁ < (κ p).1, ∀ t ∈ Ioo t₁ (κ p).1, (t, (κ p).2) ∈ κ.target ∧ κ.symm (t, (κ p).2) ∈ U ∧
      κ.symm (t, (κ p).2) ∈ A ∧ κ.symm (t, (κ p).2) ∈ O ∧ C.le ⊤ (κ.symm (t, (κ p).2)) p := by
  obtain ⟨ε, hε, h⟩ := exists_prod_subset hp (inter_mem (hA.mem_nhds hpA) hO)
  refine ⟨(κ p).1 - ε, by linarith, fun t ht => ?_⟩
  have hd : dist (κ p).2 (κ p).2 < ε := by rwa [dist_self]
  have hin : ∀ s ∈ Icc t (κ p).1, |s - (κ p).1| < ε := fun s hs => by
    rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, ht.1]
  obtain ⟨h1, h2, h3⟩ := h t _ (hin t ⟨le_rfl, ht.2.le⟩) hd
  have hle : C.le ⊤ (κ.symm (t, (κ p).2)) p := by
    have := hV (κ p).2 t (κ p).1 ht.2.le fun s hs => (h s _ (hin s hs) hd).1
    rwa [show ((κ p).1, (κ p).2) = κ p from rfl, κ.left_inv hp] at this
  refine ⟨h1, (hsp _ h2 hle).resolve_right fun he => ?_, h2, h3, hle⟩
  have h4 : κ (κ.symm (t, (κ p).2)) = κ p := by rw [mem_singleton_iff.1 he]
  rw [κ.right_inv h1] at h4
  exact ht.2.ne (congrArg Prod.fst h4)

variable [NormedSpace ℝ F]

/-- **The box.** -/
theorem exists_box (hV : VertCausal C κ) (hp : p ∈ κ.source) {U : Opens M} (hU : C.CausallyConvexIn (U : Set M) ⊤)
    {A : Set M} (hA : IsOpen A) (hAf : ∀ x ∈ A, ∀ y, C.le ⊤ x y → y ∈ A) {t₁ : ℝ} (ht₁ : t₁ < (κ p).1)
    (hline : ∀ t ∈ Ioo t₁ (κ p).1, (t, (κ p).2) ∈ κ.target ∧ κ.symm (t, (κ p).2) ∈ U ∧ κ.symm (t, (κ p).2) ∈ A)
    {P : Set M} (hP : P ∈ 𝓝 p) :
    ∃ O : Opens M, p ∈ O ∧ (O : Set M) ⊆ P ∧ IsPreconnected ((O : Set M) ∩ U ∩ A) ∧
      ∃ t ∈ Ioo t₁ (κ p).1, κ.symm (t, (κ p).2) ∈ (O : Set M) := by
  set t₀ := (κ p).1 with ht₀
  set z₀ := (κ p).2 with hz₀
  obtain ⟨ε, hε, h⟩ := exists_prod_subset hp hP
  -- the level of the disc
  obtain ⟨c, hc₁, hc₀⟩ : ∃ c, max t₁ (t₀ - ε) < c ∧ c < t₀ := exists_between (max_lt ht₁ (by linarith))
  have hcI : c ∈ Ioo t₁ t₀ := ⟨(le_max_left _ _).trans_lt hc₁, hc₀⟩
  have hcε : t₀ - ε < c := (le_max_right _ _).trans_lt hc₁
  obtain ⟨hcT, hcU, hcA⟩ := hline c hcI
  have hbs : κ.symm (c, z₀) ∈ κ.source := κ.map_target hcT
  obtain ⟨δ, hδ, hD⟩ := exists_prod_subset (κ := κ) hbs
    (inter_mem (U.isOpen.mem_nhds hcU) (hA.mem_nhds hcA))
  rw [κ.right_inv hcT] at hD
  simp only at hD
  set r := min (min δ ε) (c - (t₀ - ε)) with hr
  have hr0 : 0 < r := lt_min (lt_min hδ hε) (by linarith)
  have hrδ : r ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hrε : r ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  have hrc : r ≤ c - (t₀ - ε) := min_le_right _ _
  let B : Set (ℝ × F) := Ioo (c - r) (t₀ + ε) ×ˢ ball z₀ r
  have hB : IsOpen B := isOpen_Ioo.prod isOpen_ball
  have hBin : ∀ s z, (s, z) ∈ B → (s, z) ∈ κ.target ∧ κ.symm (s, z) ∈ P := fun s z hs => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hs
    refine h s z ?_ ((mem_ball.1 h3).trans_le hrε)
    rw [abs_lt]; constructor <;> linarith
  let O : Opens M := ⟨κ.source ∩ κ ⁻¹' B, κ.isOpen_inter_preimage hB⟩
  have hOs : ∀ s z, (s, z) ∈ B → κ.symm (s, z) ∈ (O : Set M) := fun s z hs => by
    have h1 := (hBin s z hs).1
    refine ⟨κ.map_target h1, ?_⟩
    rw [mem_preimage, κ.right_inv h1]; exact hs
  have hcB : (c, z₀) ∈ B := ⟨⟨by linarith, by linarith⟩, mem_ball_self hr0⟩
  -- the disc, thickened
  set E : Set (ℝ × F) := Ioo (c - r) (c + r) ×ˢ ball z₀ r with hE
  have hEB : ∀ s z, (s, z) ∈ E → c + r ≤ t₀ + ε ∨ s < t₀ + ε → (s, z) ∈ B := fun s z hs h' => by
    refine ⟨⟨hs.1.1, ?_⟩, hs.2⟩
    rcases h' with h' | h'
    · exact hs.1.2.trans_le h'
    · exact h'
  have hcr : c + r ≤ t₀ + ε := by linarith
  have hEW : κ.symm '' E ⊆ (O : Set M) ∩ U ∩ A := by
    rintro _ ⟨⟨s, z⟩, hs, rfl⟩
    have h1 := hD s z (by rw [abs_lt]; constructor <;> linarith [hs.1.1, hs.1.2])
      ((mem_ball.1 hs.2).trans_le hrδ)
    exact ⟨⟨hOs s z (hEB s z hs (Or.inl hcr)), h1.2.1⟩, h1.2.2⟩
  have hET : E ⊆ κ.target := fun ⟨s, z⟩ hs => (hBin s z (hEB s z hs (Or.inl hcr))).1
  have hEc : IsPreconnected (κ.symm '' E) := (isPreconnected_Ioo.prod
    (convex_ball z₀ r).isPreconnected).image _ (κ.continuousOn_symm.mono hET)
  have hcE : (c, z₀) ∈ E := ⟨⟨by linarith, by linarith⟩, mem_ball_self hr0⟩
  refine ⟨O, ⟨hp, ?_⟩, ?_, ?_, c, hcI, hOs c z₀ hcB⟩
  · exact ⟨⟨by linarith, by linarith⟩, mem_ball_self hr0⟩
  · rintro x ⟨hx, hxB⟩
    have := (hBin (κ x).1 (κ x).2 hxB).2
    rwa [show ((κ x).1, (κ x).2) = κ x from rfl, κ.left_inv hx] at this
  · refine isPreconnected_of_forall (κ.symm (c, z₀)) fun x hx => ?_
    obtain ⟨⟨⟨hxs, hxB⟩, hxU⟩, hxA⟩ := hx
    obtain ⟨⟨hx1, hx2⟩, hx3⟩ := hxB
    have hxe : κ.symm ((κ x).1, (κ x).2) = x := κ.left_inv hxs
    rcases lt_or_ge (κ x).1 (c + r) with hlt | hge
    · exact ⟨_, hEW, ⟨_, hcE, rfl⟩, ⟨((κ x).1, (κ x).2), ⟨⟨hx1, hlt⟩, hx3⟩, hxe⟩, hEc⟩
    · -- down the vertical line of `x`
      have hsegB : ∀ s ∈ Icc c (κ x).1, (s, (κ x).2) ∈ B := fun s hs =>
        ⟨⟨by linarith [hs.1], hs.2.trans_lt hx2⟩, hx3⟩
      have hcx : c ≤ (κ x).1 := by linarith
      have hbot : (c, (κ x).2) ∈ E := ⟨⟨by linarith, by linarith⟩, hx3⟩
      have hbotW := hEW ⟨_, hbot, rfl⟩
      have hseg : (fun s => κ.symm (s, (κ x).2)) '' Icc c (κ x).1 ⊆ (O : Set M) ∩ U ∩ A := by
        rintro _ ⟨s, hs, rfl⟩
        have h1 : C.le ⊤ (κ.symm (c, (κ x).2)) (κ.symm (s, (κ x).2)) :=
          hV _ _ _ hs.1 fun s' hs' => (hBin _ _ (hsegB s' ⟨hs'.1, hs'.2.trans hs.2⟩)).1
        have h2 : C.le ⊤ (κ.symm (s, (κ x).2)) x := by
          have := hV (κ x).2 s (κ x).1 hs.2 fun s' hs' => (hBin _ _ (hsegB s' ⟨hs.1.trans hs'.1, hs'.2⟩)).1
          rwa [hxe] at this
        exact ⟨⟨hOs _ _ (hsegB s hs), hU.2 _ hbotW.1.2 _ hxU (Causality.mem_diamond.2 ⟨h1, h2⟩)⟩,
          hAf _ hbotW.2 _ h1⟩
      have hsegc : IsPreconnected ((fun s => κ.symm (s, (κ x).2)) '' Icc c (κ x).1) :=
        isPreconnected_Icc.image _ (κ.continuousOn_symm.comp (Continuous.continuousOn (by fun_prop))
          fun s hs => (hBin _ _ (hsegB s hs)).1)
      exact ⟨_, union_subset hEW hseg, Or.inl ⟨_, hcE, rfl⟩, Or.inr ⟨_, ⟨hcx, le_rfl⟩, hxe⟩,
        hEc.union (κ.symm (c, (κ x).2)) ⟨_, hbot, rfl⟩ ⟨c, ⟨le_rfl, hcx⟩, rfl⟩ hsegc⟩

end Vertical

/-- **One element along a segment.** -/
theorem exists_const_along {M X Γ : Type*} [TopologicalSpace M] {act : Γ → X → X} {f f' : M → X} {b : ℝ → M}
    {t₁ t₀ : ℝ} (ht : t₁ < t₀) (hb : ∀ t ∈ Ioo t₁ t₀, ContinuousAt b t)
    (hloc : ∀ t ∈ Ioo t₁ t₀, ∃ g, ∀ᶠ x in 𝓝 (b t), f' x = act g (f x))
    (huniq : ∀ t ∈ Ioo t₁ t₀, ∀ g g', (∀ᶠ x in 𝓝 (b t), act g (f x) = act g' (f x)) → g = g') :
    ∃ g, ∀ t ∈ Ioo t₁ t₀, ∀ᶠ x in 𝓝 (b t), f' x = act g (f x) := by
  obtain ⟨c, hc⟩ := exists_between ht
  haveI : Nonempty Γ := ⟨(hloc c hc).choose⟩
  choose! G hG using hloc
  refine ⟨G c, fun t ht' => ?_⟩
  have key : G c = G t := by
    refine isPreconnected_Ioo.induction₂' (fun s t => G s = G t) (fun s hs => ?_)
      (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) hc ht'
    have h1 : ∀ᶠ s' in 𝓝 s, ∀ᶠ x in 𝓝 (b s'), f' x = act (G s) (f x) :=
      (hb s hs).eventually (eventually_eventually_nhds.2 (hG s hs))
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with s' h2 hs'
    have h3 : G s = G s' := huniq s' hs' _ _ (by
      filter_upwards [h2, hG s' hs'] with x h4 h5
      rw [← h4, ← h5])
    exact ⟨h3, h3.symm⟩
  rw [key]
  exact hG t ht'

/-! ### Vertical lines read in a chart isomorphism, and upside down -/

/-- Time reversal of `ℝ × F`. -/
noncomputable def timeRev (F : Type*) [TopologicalSpace F] : ℝ × F ≃ₜ ℝ × F :=
  (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl F)

@[simp] theorem timeRev_symm_apply {F : Type*} [TopologicalSpace F] (s : ℝ) (z : F) :
    (timeRev F).symm (s, z) = (-s, z) := rfl

@[simp] theorem timeRev_apply {F : Type*} [TopologicalSpace F] (x : ℝ × F) :
    timeRev F x = (-x.1, x.2) := rfl

section Reversal

variable {M : Type*} [TopologicalSpace M] {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F]
  {C : Causality M} {D : Causality X} {e : OpenPartialHomeomorph M X} {m : X ≃ₜ ℝ × F}

theorem mem_target_trans {x : ℝ × F} : x ∈ (e.trans m.toOpenPartialHomeomorph).target ↔ m.symm x ∈ e.target := by
  rw [OpenPartialHomeomorph.trans_target]; simp

/-- Vertical lines read in a chart isomorphism. -/
theorem vertCausal_of_chartIso (he : ChartIso C D e)
    (hm : ∀ (z : F) (a b : ℝ), a ≤ b → D.CausalCurveOn ⊤ (fun t => m.symm (t, z)) a b) :
    VertCausal C (e.trans m.toOpenPartialHomeomorph) := by
  intro z a b hab hseg
  have hmem : ∀ t ∈ Icc a b, m.symm (t, z) ∈ chartImage e (chartSource e) := fun t ht => by
    rw [← SetLike.mem_coe, coe_chartImage_of_le le_rfl, coe_chartSource, e.image_source_eq_target]
    exact mem_target_trans.1 (hseg t ht)
  have h1 : CurveOn D.le (chartImage e (chartSource e)) (fun t => m.symm (t, z)) a b :=
    CurveOn.restrict (hm z a b hab) le_rfl le_rfl le_top hmem
  have h2 := ChartIso.curveOn_symm (fun N hN x hx y hy => (he N hN x hx y hy).1) D.isRelFamily_le le_rfl h1
  have h3 : C.CausalCurveOn ⊤ (fun t => e.symm (m.symm (t, z))) a b := CurveOn.mono_opens C.isRelFamily_le h2 le_top
  exact h3.le_of_le le_rfl hab le_rfl

/-- The same upside down. -/
theorem VertCausal.rev (h : VertCausal C (e.trans m.toOpenPartialHomeomorph)) :
    VertCausal C.dual (e.trans (m.trans (timeRev F)).toOpenPartialHomeomorph) := by
  intro z a b hab hseg
  refine h z (-b) (-a) (neg_le_neg hab) fun s hs => ?_
  have := mem_target_trans.1 (hseg (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  rw [Homeomorph.symm_trans_apply, timeRev_symm_apply, neg_neg] at this
  exact mem_target_trans.2 this

end Reversal

end VerticalBox

end Causal
