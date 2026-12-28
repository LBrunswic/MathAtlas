import Causal.BTZCauchyMaximal
import Causal.Remarks.SingularRowsCauchyExt
import Causal.Remarks.SingularRowsGeroch
import Causal.InextensiblePiece

/-!
# Three towers in `E₀`

Instances of `Causal.BTZCauchyMaximal` (T-abs-btz-cauchy-maximal). **No label is marked.** `E₀` is the model of a BTZ
line, `axis` the line: `C.noPast = axis` (`noPast_e0`).

* `e0_maximal`: the example of arXiv 1605.05530, `BTZ_HAL_1.tex:1434`. For a point `p` of the axis,
  `M₁ = E₀ ∖ (J⁺(p) ∪ axis)`, `M₂ = E₀ ∖ J⁺(p)`, `M₃ = E₀`. The three are different, `M₁` is Cauchy-maximal in `M₃` and `M₂`
  is BTZ-maximal: both hypotheses of `BTZTower.eq_top_of_maximal` hold.
* `e0_not_maximal`: `M₁ = E₀ ∖ axis`, `M₂ = M₃ = E₀ ∖ {(τ, 0) : τ ≤ 0}`. `M₁` is Cauchy-maximal and `M₃ ≠ E₀`: the maximality of
  `M₂` cannot be dropped.
* `e0_cauchy_needed`: `M₁ = M₂ = {T > c}`, `M₃` as before. `M₂` is BTZ-maximal and `M₃ ≠ E₀`: the maximality of `M₁` cannot be
  dropped.

## SCOPE (disclosed)

* Here, unlike the main file, a model is imported.
* The first extension of the paper's example, from `M₀ = {τ < 0, r > 0}` to `M₁`, is not treated. « Cauchy-maximal » and
  « BTZ-maximal » are among the open sets of `E₀`.
* In the second example `M₂ = M₃`, in the third `M₁ = M₂`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter TopologicalSpace

namespace BTZCauchyMaximalExample

open SingularRowsCauchyExt SingularRowsSplitting Causality

attribute [local instance] E0GX.singularGX

theorem noPast_e0 : E0.causality.noPast = E0.axis := by
  ext x
  refine ⟨fun hx => ?_, fun hx => E0.Iminus_axis hx ⊤⟩
  by_contra hn
  obtain ⟨y, hy, -⟩ := (E0.mem_Zminus_iff x).2 hn univ univ_mem
  exact (hx ▸ hy : y ∈ (∅ : Set E0))

theorem arcs : E0.causality.CausallyArcConnected := E0.causallyArcConnected

theorem pushUp_e0 : E0.causality.PushUp := SFALocal.e0_singularFlatAxioms.pushUp

theorem Iplus_nonempty (x : E0) : (E0.causality.Iplus ⊤ {x}).Nonempty := by
  obtain ⟨y, hy, -⟩ := E0.mem_Zplus x univ univ_mem
  exact ⟨y, hy⟩

/-- A causally convex open set of `E₀` has a Cauchy surface. -/
theorem exists_isCauchySurfaceOn {W : Opens E0} (hW : E0.causality.CausallyConvexIn (W : Set E0) ⊤) (hne : Nonempty W) :
    ∃ S ⊆ (W : Set E0), E0.causality.IsCauchySurfaceOn W S := by
  have he0 : SFALocalE0.E0Covered W := CupCapBTZCounterexample.e0Covered_opens SFALocalE0.nonvacuous.1 _
  obtain ⟨C, hC, -⟩ := SFALocalE0.existsUnique_isE0Natural he0
  have hGW : E0.causality.GloballyHyperbolicOn W := GloballyHyperbolicOn.of_causallyConvexIn arcs E0.globallyHyperbolic hW
  have hG : C.GloballyHyperbolic := by
    refine ⟨CupCapBTZCounterexample.isCausal_opens hC, fun p q => ?_⟩
    have hd : C.diamond ⊤ p q = Subtype.val ⁻¹' (E0.causality.diamond W p q) := by
      ext z
      simp only [mem_preimage, mem_diamond, CupCapBTZCounterexample.le_top_iff_opens hC]
    have hsub : E0.causality.diamond W (p : E0) q ⊆ W := fun z hz => E0.causality.le_mem_right (mem_diamond.1 hz).1
    rw [hd, Subtype.isCompact_iff, image_val_preimage hsub]
    exact hGW.2 p q
  obtain ⟨S, hS⟩ := SingularRowsGeroch.geroch_sing_i_imp_iii C.absolutelyMinimal (SFALocal.isoChartsCoverDEC25_of_e0 he0 hC) hG
  refine ⟨Subtype.val '' S, by rintro _ ⟨x, -, rfl⟩; exact x.2, ?_⟩
  exact (IsEMorphismOn.isCauchySurfaceOn_image_iff
    (isEMorphism_val_of_chartIso hne (hC.2.1 _ (CupCapBTZCounterexample.isAEChart_subtypeCoe _ hne)))
    Subtype.val_injective.injOn le_rfl (U := W) (by ext x; simp) (subset_univ S)).1 hS

theorem eq_of_mem_axis {x : E0} (hx : x ∈ E0.axis) : x = (x.1, (0 : ℂ)) := Prod.ext rfl hx

/-- An open set of `E₀` that meets the axis has no Cauchy surface off the axis. -/
theorem disjoint_axis {Ω : Opens E0} {S : Set E0} (hS : E0.causality.IsCauchySurfaceOn Ω S) (hSa : ∀ x ∈ S, x ∉ E0.axis)
    {x : E0} (hx : x ∈ Ω) : x ∉ E0.axis := by
  intro hxa
  have hℓ : Continuous fun τ : ℝ => ((τ, 0) : E0) := by fun_prop
  have hcurve : ∀ a b : ℝ, a ≤ b → (∀ τ ∈ Icc a b, ((τ, 0) : E0) ∈ Ω) →
      E0.causality.CausalCurveOn Ω (fun τ : ℝ => ((τ, 0) : E0)) a b := fun a b _ hmem => by
    have h := (isCausalFlow_tauFlow.inextensible ((0 : ℝ), (0 : ℂ))).1.curve a trivial b trivial
    have he : (fun t => tauFlow t ((0 : ℝ), (0 : ℂ))) = fun τ : ℝ => ((τ, 0) : E0) := funext fun t => by
      rw [tauFlow_apply, zero_add]
    rw [he] at h
    exact CurveOn.restrict h le_rfl le_rfl le_top hmem
  obtain ⟨s, -, hs⟩ := hS.exists_mem_connectedComponentIn hℓ (T := Prod.fst) continuous_fst (fun _ => rfl) hcurve
    (t := x.1) (by rw [← eq_of_mem_axis hxa]; exact hx)
  exact hSa _ hs rfl

theorem isOpen_axis_compl : IsOpen (E0.axisᶜ : Set E0) := E0.isClosed_axis.isOpen_compl

/-- `E₀ ∖ J⁺(p)`. -/
def farFrom (p : E0) : Opens E0 := ⟨(E0.causality.Jplus ⊤ {p})ᶜ,
  (E0.globallyHyperbolic.isClosed_Jplus_singleton SFALocal.e0_singularFlatAxioms.tarentin p).isOpen_compl⟩

theorem mem_farFrom {p x : E0} : x ∈ farFrom p ↔ ¬ E0.causality.le ⊤ p x :=
  not_congr Precausality.mem_Jplus_singleton

/-- `E₀ ∖ axis`. -/
def offAxis : Opens E0 := ⟨E0.axisᶜ, isOpen_axis_compl⟩

theorem offAxis_of_le {x y : E0} (hx : x ∉ E0.axis) (hxy : E0.causality.le ⊤ x y) : y ∉ E0.axis := fun hy =>
  hx (noPast_e0 ▸ mem_noPast_of_le pushUp_e0 hxy (noPast_e0 ▸ hy))

/-- **The example of arXiv 1605.05530, l.1434**: three different open sets, `M₁` Cauchy-maximal in `E₀`, `M₂` BTZ-maximal in
`E₀`, `M₃ = E₀`. -/
theorem e0_maximal {p : E0} (hp : p ∈ E0.axis) : ∃ S₁ S₂ : Set E0,
    E0.causality.BTZTower (farFrom p ⊓ offAxis) (farFrom p) ⊤ S₁ S₂ ∧ farFrom p ⊓ offAxis < farFrom p ∧ farFrom p < ⊤ ∧
      (∀ Ω : Opens E0, farFrom p ⊓ offAxis ≤ Ω → E0.causality.IsCauchySurfaceOn Ω S₁ → Ω = farFrom p ⊓ offAxis) ∧
      ∀ W : Opens E0, farFrom p ≤ W → (∀ x ∈ W, x ∉ farFrom p → x ∈ E0.causality.noPast) → W = farFrom p := by
  obtain ⟨T, hT, hTs⟩ := exists_cauchyTimeFunction
  have hpp : p ∉ farFrom p := fun h => mem_farFrom.1 h (E0.causality.le_refl trivial)
  -- a point of the axis before `p`
  obtain ⟨q, hqa, hq⟩ : ∃ q ∈ E0.axis, q ∈ farFrom p := by
    refine ⟨((p.1 - 1, 0) : E0), rfl, mem_farFrom.2 fun h => ?_⟩
    have := ((E0.le_axis_iff' (x := p) (p := ((p.1 - 1, 0) : E0)) rfl).1 (E0.le_top_iff.1 h)).2
    simp only at this
    linarith
  have hfar : ∀ {x y : E0}, y ∈ farFrom p → E0.causality.le ⊤ x y → x ∈ farFrom p := fun hy hxy =>
    mem_farFrom.2 fun h => mem_farFrom.1 hy (E0.causality.le_trans h hxy)
  have hconv₂ : E0.causality.CausallyConvexIn (farFrom p : Set E0) ⊤ :=
    ⟨fun _ _ => trivial, fun a _ b hb z hz => hfar hb (mem_diamond.1 hz).2⟩
  have hconv₁ : E0.causality.CausallyConvexIn (farFrom p ⊓ offAxis : Opens E0) ⊤ :=
    ⟨fun _ _ => trivial, fun a ha b hb z hz =>
      ⟨hfar hb.1 (mem_diamond.1 hz).2, offAxis_of_le ha.2 (mem_diamond.1 hz).1⟩⟩
  have hS₂ := isCauchySurface_level hT hTs (T p - 1)
  have hsub₂ : T ⁻¹' {T p - 1} ⊆ farFrom p := fun x hx => mem_farFrom.2 fun h => by
    have h1 := time_le_of_le hTs h
    rw [show T x = T p - 1 from hx] at h1
    linarith
  -- near a point of the axis there are points later than it, off the axis
  have hnear : ∀ (W : Opens E0) (z : E0), z ∈ W → z ∈ E0.axis → ∃ w ∈ W, w ∉ E0.axis ∧ E0.causality.le ⊤ z w := by
    intro W z hzW hz
    obtain ⟨c, b, hb, hc, hc0, hcA⟩ := exists_chronal_curve (A := offAxis) (B := W) arcs Iplus_nonempty
      (fun x _ hx => noPast_e0 ▸ not_not.1 hx) hzW
    exact ⟨c b, hc.mem b ⟨hb.le, le_rfl⟩, hcA b ⟨hb, le_rfl⟩,
      E0.causality.le_mono le_top (hc0 ▸ hc.causalCurveOn.le_of_le le_rfl hb.le le_rfl)⟩
  have hne₁ : Nonempty (farFrom p ⊓ offAxis : Opens E0) := by
    obtain ⟨w, h1, h2, -⟩ := hnear _ q hq hqa
    exact ⟨⟨w, h1, h2⟩⟩
  obtain ⟨S₁, hsub₁, hS₁⟩ := exists_isCauchySurfaceOn hconv₁ hne₁
  refine ⟨S₁, T ⁻¹' {T p - 1}, ⟨inf_le_left, le_top, fun x hx hx' => ?_, fun x hx => absurd trivial hx, hsub₁, hS₁, hsub₂,
    IsCauchySurfaceOn.of_causallyConvexIn hS₂ hconv₂ hsub₂, hS₂⟩,
    lt_of_le_of_ne inf_le_left fun h => ?_, lt_of_le_of_ne le_top fun h => hpp (h ▸ trivial), fun Ω h1 hΩ => ?_, fun W h2 hW => ?_⟩
  · rw [noPast_e0]
    by_contra hxa
    exact hx' ⟨hx, hxa⟩
  · rw [← h] at hq
    exact hq.2 hqa
  · -- `Ω` has no point of the axis, and none after `p`
    refine le_antisymm (fun x hx => ⟨mem_farFrom.2 fun hpx => ?_, disjoint_axis hΩ (fun y hy => (hsub₁ hy).2) hx⟩) h1
    have hpΩ : p ∉ Ω := fun h => disjoint_axis hΩ (fun y hy => (hsub₁ hy).2) h hp
    obtain ⟨d, b, hb, hd, -, hdΩ, hdb, hpd⟩ := exists_first_exit (C := E0.causality.dual) (B := ⊤) (y := p)
      (dual_causallyArcConnectedOn.2 arcs) hx hpΩ hpx
    obtain ⟨s, hs, t, ht, hst⟩ := exists_mem_of_leave_past (C := E0.causality.dual) (dual_causallyArcConnectedOn.2 arcs)
      (fun _ _ k1 k2 => E0.isCausal (E0.causality.le_mono le_top k2) (E0.causality.le_mono le_top k1))
      (dual_isCauchySurfaceOn.2 hΩ) hb hd hdΩ hdb
    have h2 : E0.causality.le ⊤ p (d t) := E0.causality.le_trans hpd (hd.le_of_le ht.1 ht.2.le le_rfl)
    exact mem_farFrom.1 (hsub₁ hs).1 (E0.causality.le_trans h2 (E0.causality.le_mono le_top hst))
  · refine le_antisymm (fun x hx => ?_) h2
    by_contra hn
    obtain ⟨w, hw, hwa, hxw⟩ := hnear W x hx (noPast_e0 ▸ hW x hx hn)
    refine hwa (noPast_e0 ▸ hW w hw fun h => ?_)
    exact hn (hfar h hxw)

/-- `E₀` without the half line `{(τ, 0) : τ ≤ 0}`. -/
def upper : Opens E0 := ⟨(E0.causality.Jminus ⊤ {((0 : ℝ), (0 : ℂ))})ᶜ,
  (E0.globallyHyperbolic.isClosed_Jminus_singleton SFALocal.e0_singularFlatAxioms.tarentin _).isOpen_compl⟩

theorem mem_upper {x : E0} : x ∉ upper ↔ x ∈ E0.axis ∧ x.1 ≤ 0 := by
  rw [show x ∉ upper ↔ x ∈ E0.causality.Jminus ⊤ {((0 : ℝ), (0 : ℂ))} from not_not, E0.Jminus_axis rfl]
  rfl

/-- **The BTZ-maximality of `M₂` cannot be dropped**: a tower with `M₃ ≠ E₀` and `M₁` Cauchy-maximal. By `BTZTower.enlarges`,
`M₂` has a larger BTZ-extension. -/
theorem e0_not_maximal : ∃ S₁ S₂ : Set E0, E0.causality.BTZTower offAxis upper upper S₁ S₂ ∧ offAxis < upper ∧ upper ≠ ⊤ ∧
    (∀ Ω : Opens E0, offAxis ≤ Ω → E0.causality.IsCauchySurfaceOn Ω S₁ → Ω = offAxis) ∧
      ∃ W : Opens E0, upper < W ∧ E0.causality.GloballyHyperbolicOn W ∧ ∀ x ∈ W, x ∉ upper → x ∈ E0.causality.noPast := by
  have h01 : ((0 : ℝ), (0 : ℂ)) ∉ upper := mem_upper.2 ⟨rfl, le_rfl⟩
  have h1 : ((1 : ℝ), (0 : ℂ)) ∈ upper := by
    by_contra h
    have := (mem_upper.1 h).2
    norm_num at this
  have hle : offAxis ≤ upper := fun x hx => by
    by_contra h
    exact hx (mem_upper.1 h).1
  have hupper : ∀ {x y : E0}, x ∈ upper → E0.causality.le ⊤ x y → y ∈ upper := fun {x y} hx hxy => by
    by_contra h
    refine absurd hx (show x ∉ upper from not_not.2 ?_)
    exact Precausality.mem_Jminus_singleton.2
      (E0.causality.le_trans hxy (Precausality.mem_Jminus_singleton.1 (not_not.1 h)))
  obtain ⟨S₁, hsub₁, hS₁⟩ := exists_isCauchySurfaceOn (W := offAxis)
    ⟨fun _ _ => trivial, fun a ha b _ z hz => offAxis_of_le ha (mem_diamond.1 hz).1⟩
    ⟨⟨((0 : ℝ), (1 : ℂ)), one_ne_zero⟩⟩
  obtain ⟨S₂, hsub₂, hS₂⟩ := exists_isCauchySurfaceOn (W := upper)
    ⟨fun _ _ => trivial, fun a ha b _ z hz => hupper ha (mem_diamond.1 hz).1⟩ ⟨⟨_, h1⟩⟩
  have hne : upper ≠ ⊤ := fun h => h01 (h ▸ trivial)
  have htow : E0.causality.BTZTower offAxis upper upper S₁ S₂ :=
    { le₁₂ := hle
      le₂₃ := le_rfl
      miss₁ := fun x _ hx => noPast_e0 ▸ not_not.1 hx
      miss₃ := fun x hx => noPast_e0 ▸ (mem_upper.1 hx).1
      sub₁ := hsub₁
      cauchy₁ := hS₁
      sub₂ := hsub₂
      cauchy₂ := hS₂
      cauchy₃ := hS₂ }
  have hmax : ∀ Ω : Opens E0, offAxis ≤ Ω → E0.causality.IsCauchySurfaceOn Ω S₁ → Ω = offAxis := fun Ω k1 hΩ =>
    le_antisymm (fun x hx => disjoint_axis hΩ (fun y hy => hsub₁ hy) hx) k1
  refine ⟨S₁, S₂, htow, lt_of_le_of_ne hle fun h => ?_, hne, hmax, ?_⟩
  · rw [← h] at h1
    exact h1 rfl
  · rcases htow.enlarges arcs pushUp_e0 Iplus_nonempty E0.globallyHyperbolic hne with
      ⟨Ω, k1, -, -, -, k5, -⟩ | ⟨W, k1, -, k3, k4, -⟩
    · exact absurd (hmax Ω k1.le k5) k1.ne'
    · exact ⟨W, k1, k3, k4⟩

/-- **The Cauchy-maximality of `M₁` cannot be dropped**: a tower with `M₃ ≠ E₀` and `M₂` BTZ-maximal. `M₁ = M₂ = {T > c}`, for a
Cauchy time function `T` and `c` larger than its value at `(0, 0)`. -/
theorem e0_cauchy_needed : ∃ (V : Opens E0) (S : Set E0), E0.causality.BTZTower V V upper S S ∧ upper ≠ ⊤ ∧
    ∀ W : Opens E0, V ≤ W → (∀ x ∈ W, x ∉ V → x ∈ E0.causality.noPast) → W = V := by
  obtain ⟨T, hT, hTs⟩ := exists_cauchyTimeFunction
  have hTc := hT.1.continuous
  set o : E0 := ((0 : ℝ), (0 : ℂ)) with ho
  let V : Opens E0 := ⟨{x | T o + 1 < T x}, isOpen_lt continuous_const hTc⟩
  have hsub : T ⁻¹' {T o + 2} ⊆ V := fun x hx => by
    show T o + 1 < T x
    rw [show T x = T o + 2 from hx]; linarith
  have hS := isCauchySurface_level hT hTs (T o + 2)
  have hV : V ≤ upper := fun x hx => by
    by_contra h
    have h1 := time_le_of_le hTs (Precausality.mem_Jminus_singleton.1 (not_not.1 h))
    have h2 : T o + 1 < T x := hx
    linarith
  have hconvV : E0.causality.CausallyConvexIn (V : Set E0) ⊤ := ⟨fun _ _ => trivial, fun a ha b _ z hz =>
    lt_of_lt_of_le (show T o + 1 < T a from ha) (time_le_of_le hTs (mem_diamond.1 hz).1)⟩
  have hconvU : E0.causality.CausallyConvexIn (upper : Set E0) ⊤ := ⟨fun _ _ => trivial, fun a ha b _ z hz h =>
    ha (Precausality.mem_Jminus_singleton.2
      (E0.causality.le_trans (mem_diamond.1 hz).1 (Precausality.mem_Jminus_singleton.1 h)))⟩
  have ho₁ : ((0 : ℝ), (0 : ℂ)) ∉ upper := mem_upper.2 ⟨rfl, le_rfl⟩
  have hSV := IsCauchySurfaceOn.of_causallyConvexIn hS hconvV hsub
  refine ⟨V, T ⁻¹' {T o + 2}, ⟨le_rfl, hV, fun x hx hx' => absurd hx hx', fun x hx => noPast_e0 ▸ (mem_upper.1 hx).1, hsub, hSV,
    hsub, hSV, IsCauchySurfaceOn.of_causallyConvexIn hS hconvU fun x hx => hV (hsub hx)⟩,
    fun h => ho₁ (h ▸ trivial),
    fun W h1 hW => le_antisymm (fun x hx => ?_) h1⟩
  by_contra hn
  have hxa : x ∈ E0.axis := noPast_e0 ▸ hW x hx hn
  have hTx : T x ≤ T o + 1 := not_lt.1 hn
  -- just before `x` on the axis, `T` is smaller, so also nearby, off the axis
  have hflow : Continuous fun s : ℝ => tauFlow s x := tauFlow.continuous continuous_id continuous_const
  have h0 : tauFlow 0 x = x := tauFlow.map_zero_apply x
  obtain ⟨s, hsW, hs⟩ : ∃ s : ℝ, tauFlow s x ∈ W ∧ s < 0 := by
    have hev : ∀ᶠ s in 𝓝[<] (0 : ℝ), tauFlow s x ∈ W :=
      (hflow.tendsto 0).eventually (W.isOpen.mem_nhds (by rw [h0]; exact hx)) |>.filter_mono nhdsWithin_le_nhds
    exact (hev.and self_mem_nhdsWithin).exists
  have hTs' : T (tauFlow s x) < T x := by
    have := time_lt_of_lt hTs x hs
    rwa [h0] at this
  let O : Opens E0 := W ⊓ ⟨{y | T y < T x}, isOpen_lt hTc continuous_const⟩
  obtain ⟨c, b, hb, hc, -, hcA⟩ := exists_chronal_curve (A := offAxis) (B := O) (z := tauFlow s x) arcs Iplus_nonempty
    (fun x _ hx => noPast_e0 ▸ not_not.1 hx) ⟨hsW, hTs'⟩
  have hw := hc.mem b ⟨hb.le, le_rfl⟩
  refine hcA b ⟨hb, le_rfl⟩ (noPast_e0 ▸ hW (c b) hw.1 fun h => ?_)
  have h2 : T o + 1 < T (c b) := h
  have h3 : T (c b) < T x := hw.2
  linarith

end BTZCauchyMaximalExample

end Causal
