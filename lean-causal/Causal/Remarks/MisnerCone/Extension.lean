import Causal.Remarks.MisnerCone.Regular
import Causal.Remarks.MassAModelsInstance

/-!
# Every manifold containing a Misner singularity

**No label is certified here**; assembled and scoped in
`Causal.Remarks.MisnerCone`.
Cited, unmarked: `cexemple:misner_tarentin` — `ETT.tex:1368`.

* `Causality.not_tarentin_of_no_past_accumulating`: if every point of a set `S` has no past
  (`J⁻(s) = {s}`) and `x ∈ S` is not isolated in `S`, the spacetime is not tarentin. This is the
  inference of `ETT.tex:1370–1371`, where « a singular point » is any of them and they form a line.
* `Causality.Jminus_eq_singleton_of_local`: having no past is a local property (the gluing clause).
* `not_tarentin_of_chartIso`: a T1 space with any causality, an open subset of which is isomorphic
  to a neighbourhood of a point of the line of a Misner cone, is not tarentin.
* `le_iff_fromLine`, `lt_iff_fromLine`: a relation from a point of the line is realised by a
  continuous curve which at positive parameters is a causal curve **of the regular part**; so the
  causality at the line is determined by the flat regular part (`chartIso_of_regularPush`).

Target `T-loc-misner-cone`. Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via
`lakefile.toml`.
-/

namespace Causal

open Set Filter Topology TopologicalSpace Function
open scoped Real

/-! ### No past at a non-isolated set of points -/

section Abstract

variable {M : Type*} [TopologicalSpace M] {C : Causality M} {x : M} {S : Set M}

/-- **"The singular points have no past, hence `M` is not tarentin"** (`ETT.tex:1370–1371`), a
valid inference: the set of those points, a line, has no isolated point, and another such point `s` near
`x` cannot be in `J⁺(x)`, since `x` would be in its past. -/
theorem Causality.not_tarentin_of_no_past_accumulating (hS : ∀ s ∈ S, C.Jminus ⊤ {s} = {s})
    (hx : x ∈ S) (hacc : ∀ N ∈ 𝓝 x, ∃ s ∈ N, s ∈ S ∧ s ≠ x) : ¬ C.Tarentin := by
  refine Causality.not_tarentin_of_Jminus_eq (hS x hx) fun h => ?_
  obtain ⟨s, hsJ, hsS, hne⟩ := hacc _ h
  have : x ∈ C.Jminus ⊤ {s} :=
    Precausality.mem_Jminus_singleton.2 (Precausality.mem_Jplus_singleton.1 hsJ)
  rw [hS s hsS] at this
  exact hne this.symm

/-- **Having no past is local**: if some open `W ∋ x` has `J⁻_W(x) = {x}`, then `J⁻_M(x) = {x}`. -/
theorem Causality.Jminus_eq_singleton_of_local [T1Space M] {W : Opens M} (hxW : x ∈ W)
    (h : ∀ y, C.le W y x → y = x) : C.Jminus ⊤ {x} = {x} := by
  ext y
  rw [Precausality.mem_Jminus_singleton, mem_singleton_iff]
  refine ⟨fun hyx => ?_, fun hyx => by rw [hyx]; exact C.le_refl trivial⟩
  let O : Opens M := ⟨{x}ᶜ, isOpen_compl_singleton⟩
  have hcov : ∀ z ∈ (⊤ : Opens M), ∃ N ∈ ({W, O} : Set (Opens M)), z ∈ N := fun z _ => by
    by_cases hz : z = x
    · exact ⟨W, Or.inl rfl, hz ▸ hxW⟩
    · exact ⟨O, Or.inr rfl, hz⟩
  have key := (C.absolutelyMinimalOn ⊤ _ hcov ⊤ le_rfl y x).1 hyx
  have hstep : ∀ a, (∃ N ∈ ({W, O} : Set (Opens M)), C.le (⊤ ⊓ N) a x) → a = x := by
    rintro a ⟨N, hN | hN, hax⟩
    · rw [hN] at hax; exact h a (C.le_mono inf_le_right hax)
    · rw [hN] at hax; exact absurd rfl (C.le_mem_right hax).2
  clear hyx
  induction key using Relation.TransGen.head_induction_on with
  | single h => exact hstep _ h
  | head h _ ih => rw [ih] at h; exact hstep _ h

end Abstract

namespace Misner

open E0 (rad rad_nonneg rad_eq_zero rad_pos continuous_rad axis relOn isRelFamily_relOn)

variable {β β' : ℝ} [Fact (0 < β)] [Fact (0 < β')] {x y z p : ℝ × ℂ}

section Chart

variable {N : Type*} [TopologicalSpace N] [T1Space N] {D : Causality N}
  {e : OpenPartialHomeomorph N (MisnerCone β)}

/-- At a point sent to the line by a chart into a Misner cone which is an isomorphism of
topological spacetimes, `J⁻(x) = {x}`, in the whole of `N`. -/
theorem Jminus_of_chartIso (he : ChartIso D (causality β) e) {x : N} (hx : x ∈ e.source)
    (hxa : e x ∈ axis) : D.Jminus ⊤ {x} = {x} := by
  refine Causality.Jminus_eq_singleton_of_local (W := chartSource e) hx fun y hy => ?_
  have hys := D.le_mem_left hy
  have h := ((he _ le_rfl y hys x hx).1).1 hy
  exact e.injOn hys hx (eq_of_le_axis hxa h)

omit [T1Space N] [Fact (0 < β)] in
/-- Such points are not isolated among themselves. -/
theorem exists_line_ne {x : N} (hx : x ∈ e.source) (hxa : e x ∈ axis) {U : Set N} (hU : U ∈ 𝓝 x) :
    ∃ s ∈ U, (s ∈ e.source ∧ e s ∈ axis) ∧ s ≠ x := by
  have hU' : e.symm ⁻¹' (U ∩ e.source) ∈ 𝓝 (e x) :=
    (e.continuousAt_symm (e.map_source hx)).preimage_mem_nhds (by
      rw [e.left_inv hx]; exact inter_mem hU (e.open_source.mem_nhds hx))
  obtain ⟨q, ⟨⟨hqU, hqs⟩, hqt⟩, hqa, hne⟩ :=
    exists_axis_ne hxa (inter_mem hU' (e.open_target.mem_nhds (e.map_source hx)))
  refine ⟨e.symm q, hqU, ⟨hqs, by rw [e.right_inv hqt]; exact hqa⟩, fun h => hne ?_⟩
  rw [← h, e.right_inv hqt]

/-- At such a point `J⁺(x)` is not a neighbourhood of `x`, in the whole of `N`. -/
theorem Jplus_of_chartIso (he : ChartIso D (causality β) e) {x : N} (hx : x ∈ e.source)
    (hxa : e x ∈ axis) : D.Jplus ⊤ {x} ∉ 𝓝 x := fun h => by
  obtain ⟨s, hsJ, ⟨hs, hsa⟩, hne⟩ := exists_line_ne hx hxa h
  have : x ∈ D.Jminus ⊤ {s} :=
    Precausality.mem_Jminus_singleton.2 (Precausality.mem_Jplus_singleton.1 hsJ)
  rw [Jminus_of_chartIso he hs hsa] at this
  exact hne this.symm

/-- **Any spacetime containing a Misner singularity is not tarentin** (`cexemple:misner_tarentin`):
`N` is any T1 space with any causality, and some open subset of it containing `x` is isomorphic,
as a topological spacetime, to an open subset of a Misner cone, `x` going to the singular line. -/
theorem not_tarentin_of_chartIso (he : ChartIso D (causality β) e) {x : N} (hx : x ∈ e.source)
    (hxa : e x ∈ axis) : ¬ D.Tarentin :=
  Causality.not_tarentin_of_no_past_accumulating (S := {s | s ∈ e.source ∧ e s ∈ axis})
    (fun _ hs => Jminus_of_chartIso he hs.1 hs.2) ⟨hx, hxa⟩ fun _ hU => exists_line_ne hx hxa hU

end Chart

/-! ### The causality from the curves of the regular part -/

/-- The regular part `{T > 0}`, as an open set. -/
def regOpens : Opens (ℝ × ℂ) := ⟨axisᶜ, E0.isClosed_axis.isOpen_compl⟩

theorem mem_regOpens : x ∈ regOpens ↔ x ∉ axis := Iff.rfl

omit [Fact (0 < β)] in
theorem mem_reg_of_le (h : Le β x y) (hx : x ∉ axis) : y ∉ axis :=
  rad_pos.1 ((rad_pos.2 hx).trans_le h.closed.1)

/-- Between points of `U`, one of them regular at the start: `≤_U` is `≤` of the regular part. -/
theorem le_iff_of_regular {U : Opens (ℝ × ℂ)} (hx : x ∉ axis) :
    ((causality β).le U x y ↔ (causality β).le (U ⊓ regOpens) x y) ∧
      ((causality β).lt U x y ↔ (causality β).lt (U ⊓ regOpens) x y) := by
  constructor
  · refine ⟨fun h => ?_, (causality β).le_mono inf_le_left⟩
    obtain ⟨c, hc, rfl, rfl⟩ := exists_curveOn_cle h
    have hc' : (causality β).CausalCurveOn U c 0 1 := hc
    exact Causality.CausalCurveOn.le_of_le (hc'.restrict (W' := U ⊓ regOpens) le_rfl le_rfl
      inf_le_left fun t ht => ⟨hc.mem t ht, mem_reg_of_le
        (CLe.le (hc'.le_of_le le_rfl ht.1 ht.2)) hx⟩) le_rfl zero_le_one le_rfl
  · refine ⟨fun h => ?_, (causality β).lt_mono inf_le_left⟩
    obtain ⟨c, hc, rfl, rfl⟩ := exists_curveOn_clt h
    have hc' : (causality β).ChronalCurveOn U c 0 1 := hc
    exact Causality.ChronalCurveOn.lt_of_lt (hc'.restrict (W' := U ⊓ regOpens) le_rfl le_rfl
      inf_le_left fun t ht => ⟨hc.mem t ht, mem_reg_of_le
        (CLe.le (hc'.causalCurveOn.le_of_le le_rfl ht.1 ht.2)) hx⟩) le_rfl zero_lt_one le_rfl

variable (β) in
/-- `c` is a continuous curve of `U` over `[0, 1]` from the point `x` of the line, which at every
positive parameter is in the regular part, and there is a curve for `r` (`≤` or `≪`). -/
structure FromLine (r : Opens (ℝ × ℂ) → ℝ × ℂ → ℝ × ℂ → Prop) (U : Opens (ℝ × ℂ))
    (c : ℝ → ℝ × ℂ) (x y : ℝ × ℂ) : Prop where
  cont : ContinuousOn c (Icc 0 1)
  left : c 0 = x
  right : c 1 = y
  mem : x ∈ U
  curve : ∀ s ∈ Ioc (0 : ℝ) 1, CurveOn r (U ⊓ regOpens) c s 1

omit [Fact (0 < β)] in
/-- A curve of `U` from `x ∈ Δ` to `y ≠ x`, cut at its last point on the line. -/
theorem exists_fromLine {r : Opens (ℝ × ℂ) → ℝ × ℂ → ℝ × ℂ → Prop} (hr : IsRelFamily r)
    (hrle : ∀ N a b, r N a b → Le β a b) {U : Opens (ℝ × ℂ)} {c : ℝ → ℝ × ℂ}
    (hc : CurveOn r U c 0 1) (hx : c 0 ∈ axis) (hne : c 0 ≠ c 1) :
    ∃ d, FromLine r U d (c 0) (c 1) := by
  have hcont := hc.continuousOn hr
  have hle : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s < t → Le β (c s) (c t) :=
    fun s hs t ht hst => hrle _ _ _ (hc.rel_of_lt hr hs.1 hst ht.2)
  set S : Set ℝ := Icc 0 1 ∩ c ⁻¹' axis with hSdef
  have hSc : IsCompact S :=
    isCompact_Icc.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed isClosed_Icc
      E0.isClosed_axis) inter_subset_left
  have hS0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, hx⟩
  obtain ⟨t₀, ht₀, hmax⟩ := hSc.exists_isMaxOn ⟨0, hS0⟩ continuousOn_id
  have hct₀ : c t₀ = c 0 := by
    rcases ht₀.1.1.eq_or_lt with h | h
    · rw [← h]
    · exact ((hle 0 hS0.1 t₀ ht₀.1 h).eq_of_axis ht₀.2).symm
  have ht₀1 : t₀ < 1 := lt_of_le_of_ne ht₀.1.2 fun h => hne (by rw [← hct₀, h])
  have hpos : 0 < 1 - t₀ := sub_pos.2 ht₀1
  have hreg : ∀ t ∈ Ioc t₀ 1, c t ∉ axis := fun t ht hta =>
    absurd (hmax (a := t) ⟨⟨ht₀.1.1.trans ht.1.le, ht.2⟩, hta⟩) (not_le.2 ht.1)
  refine ⟨fun s => c ((1 - t₀) * s + t₀), ?_, by simp [hct₀], by simp, hc.mem 0 hS0.1, ?_⟩
  · refine hcont.comp (by fun_prop) fun s hs => ?_
    exact ⟨by nlinarith [hs.1, ht₀.1.1], by nlinarith [hs.2]⟩
  · intro s hs
    have hs' : t₀ < (1 - t₀) * s + t₀ := by nlinarith [mul_pos hpos hs.1]
    refine CurveOn.comp_affine hpos ?_
    rw [show (1 - t₀) * 1 + t₀ = 1 by ring]
    exact hc.restrict (ht₀.1.1.trans hs'.le) le_rfl inf_le_left fun t ht =>
      ⟨hc.mem t ⟨ht₀.1.1.trans (hs'.le.trans ht.1), ht.2⟩, hreg t ⟨hs'.trans_le ht.1, ht.2⟩⟩

omit [Fact (0 < β)] in
/-- The start of such a curve is `≼` its other points: a limit of the relations of the regular
part. -/
theorem FromLine.le_start {r : Opens (ℝ × ℂ) → ℝ × ℂ → ℝ × ℂ → Prop} (hr : IsRelFamily r)
    (hrle : ∀ N a b, r N a b → Le β a b) {U : Opens (ℝ × ℂ)} {c : ℝ → ℝ × ℂ} (hx : x ∈ axis)
    (h : FromLine r U c x y) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : Le β x (c t) := by
  rw [le_axis_iff hx]
  have h0 : Tendsto c (𝓝[Ioo 0 t] 0) (𝓝 x) := by
    have := h.cont 0 ⟨le_rfl, zero_le_one⟩
    rw [ContinuousWithinAt, h.left] at this
    exact this.mono_left (nhdsWithin_mono _ fun s hs => ⟨hs.1.le, hs.2.le.trans ht.2⟩)
  have hne : (𝓝[Ioo 0 t] (0 : ℝ)).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsGT ht.1]; infer_instance
  have hlim : Tendsto (fun s => |(c t).1 - (c s).1| - (rad (c t) - rad (c s))) (𝓝[Ioo 0 t] 0)
      (𝓝 (|(c t).1 - x.1| - (rad (c t) - rad x))) := by
    have hg : Continuous fun w : ℝ × ℂ => |(c t).1 - w.1| - (rad (c t) - rad w) := by
      have := continuous_rad; fun_prop
    exact (hg.tendsto x).comp h0
  have := le_of_tendsto hlim (b := 0) (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have := (hrle _ _ _ ((h.curve s ⟨hs.1, hs.2.le.trans ht.2⟩).rel_of_lt hr le_rfl hs.2
        ht.2)).closed.2
    linarith)
  rw [rad_eq_zero.2 hx] at this
  linarith

/-- **Curves from the line, `≤`**: for `x ∈ Δ`, `x ≤_U y` iff `y = x` or a continuous curve of `U`
from `x` to `y` is, at positive parameters, a causal curve of the regular part. -/
theorem le_iff_fromLine {U : Opens (ℝ × ℂ)} (hx : x ∈ axis) :
    (causality β).le U x y ↔ (x ∈ U ∧ x = y) ∨ ∃ c, FromLine (causality β).le U c x y := by
  constructor
  · intro h
    by_cases hxy : x = y
    · exact Or.inl ⟨h.mem_left, hxy⟩
    · obtain ⟨c, hc, rfl, rfl⟩ := exists_curveOn_cle h
      exact Or.inr (exists_fromLine (β := β) (Precausality.isRelFamily_le _)
        (fun _ _ _ h => CLe.le h) hc hx hxy)
  · rintro (⟨hxU, rfl⟩ | ⟨c, h⟩)
    · exact (causality β).le_refl hxU
    · have hst := fun t ht => h.le_start (β := β) (Precausality.isRelFamily_le _)
        (fun _ _ _ h => CLe.le h) hx (t := t) ht
      refine ⟨0, 1, zero_le_one, c, E0.curveOn_of_continuousOn h.cont (fun t ht => ?_)
        fun s hs t ht hst' => ?_, h.left, h.right⟩
      · rcases ht.1.eq_or_lt with h0 | h0
        · rw [← h0, h.left]; exact h.mem
        · exact ((h.curve t ⟨h0, ht.2⟩).mem t ⟨le_rfl, ht.2⟩).1
      · rcases hs.1.eq_or_lt with h0 | h0
        · rw [← h0, h.left]; exact hst t ⟨h0 ▸ hst', ht.2⟩
        · exact CLe.le ((h.curve s ⟨h0, hs.2⟩).rel_of_lt (Precausality.isRelFamily_le _) le_rfl
            hst' ht.2)

/-- **Curves from the line, `≪`**. -/
theorem lt_iff_fromLine {U : Opens (ℝ × ℂ)} (hx : x ∈ axis) :
    (causality β).lt U x y ↔ ∃ c, FromLine (causality β).lt U c x y := by
  constructor
  · intro h
    have hxy : x ≠ y := fun e => not_lt_axis (β := β) (x := x) (e ▸ hx) (CLt.lt h)
    obtain ⟨c, hc, rfl, rfl⟩ := exists_curveOn_clt h
    exact exists_fromLine (β := β) (Precausality.isRelFamily_lt _)
      (fun _ _ _ h => (CLt.lt h).le) hc hx hxy
  · rintro ⟨c, h⟩
    have hst := fun t ht => h.le_start (β := β) (Precausality.isRelFamily_lt _)
      (fun _ _ _ h => (CLt.lt h).le) hx (t := t) ht
    have hlt : ∀ s t, 0 < s → s < t → t ≤ 1 → Lt β (c s) (c t) := fun s t h0 hst' ht =>
      CLt.lt ((h.curve s ⟨h0, hst'.le.trans ht⟩).rel_of_lt (Precausality.isRelFamily_lt _) le_rfl
        hst' ht)
    refine ⟨0, 1, zero_lt_one, c, E0.curveOn_of_continuousOn h.cont (fun t ht => ?_)
      fun s hs t ht hst' => ?_, h.left, h.right⟩
    · rcases ht.1.eq_or_lt with h0 | h0
      · rw [← h0, h.left]; exact h.mem
      · exact ((h.curve t ⟨h0, ht.2⟩).mem t ⟨le_rfl, ht.2⟩).1
    · rcases hs.1.eq_or_lt with h0 | h0
      · have ht0 : 0 < t := h0 ▸ hst'
        rw [← h0, h.left]
        exact (hst (t / 2) ⟨by linarith, by linarith [ht.2]⟩).trans_lt
          (hlt (t / 2) t (by linarith) (by linarith) ht.2)
      · exact hlt s t h0 hst' ht.2

/-! ### The almost-everywhere isomorphisms between Misner cones -/

section Iso

variable {ψ : OpenPartialHomeomorph (ℝ × ℂ) (ℝ × ℂ)}

/-- What a homeomorphism of open subsets must do to carry the causality of one cone into that of
another: respect the line, and carry the relations of the regular part. -/
structure RegularPush (β β' : ℝ) [Fact (0 < β)] [Fact (0 < β')]
    (ψ : OpenPartialHomeomorph (ℝ × ℂ) (ℝ × ℂ)) : Prop where
  axis_iff : ∀ x ∈ ψ.source, x ∈ axis ↔ ψ x ∈ axis
  push_le : ∀ V : Opens (ℝ × ℂ), V ≤ chartSource ψ → V ≤ regOpens → ∀ x y,
    (causality β).le V x y → (causality β').le (chartImage ψ V) (ψ x) (ψ y)
  push_lt : ∀ V : Opens (ℝ × ℂ), V ≤ chartSource ψ → V ≤ regOpens → ∀ x y,
    (causality β).lt V x y → (causality β').lt (chartImage ψ V) (ψ x) (ψ y)

theorem RegularPush.curve (h : RegularPush β β' ψ)
    {r r' : Opens (ℝ × ℂ) → ℝ × ℂ → ℝ × ℂ → Prop} (hr' : IsRelFamily r')
    (hpush : ∀ V : Opens (ℝ × ℂ), V ≤ chartSource ψ → V ≤ regOpens → ∀ x y,
      r V x y → r' (chartImage ψ V) (ψ x) (ψ y))
    {U : Opens (ℝ × ℂ)} (hU : U ≤ chartSource ψ) {c : ℝ → ℝ × ℂ} {a b : ℝ}
    (hc : CurveOn r (U ⊓ regOpens) c a b) :
    CurveOn r' (chartImage ψ U ⊓ regOpens) (fun t => ψ (c t)) a b where
  mem t ht := by
    have h1 := hc.mem t ht
    exact ⟨mem_chartImage_of_mem (hU h1.1) h1.1, fun h2 => h1.2 ((h.axis_iff _ (hU h1.1)).2 h2)⟩
  rel t ht N hN htN := by
    have h1 := hc.mem t ht
    let V : Opens (ℝ × ℂ) := ⟨ψ.source ∩ ψ ⁻¹' N, ψ.isOpen_inter_preimage N.isOpen⟩
    obtain ⟨l, u, hl, hu, hrel⟩ := hc.rel t ht ((U ⊓ regOpens) ⊓ V) inf_le_left
      ⟨h1, hU h1.1, htN⟩
    refine ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 => ?_⟩
    refine hr'.mono ?_ (hpush _ (inf_le_left.trans (inf_le_left.trans hU))
      (inf_le_left.trans inf_le_right) _ _ (hrel s hs s' hs' h1 h2 h3))
    rintro _ ⟨w, ⟨-, hw⟩, rfl⟩
    exact hw.2.2

theorem RegularPush.fromLine (h : RegularPush β β' ψ)
    {r r' : Opens (ℝ × ℂ) → ℝ × ℂ → ℝ × ℂ → Prop} (hr' : IsRelFamily r')
    (hpush : ∀ V : Opens (ℝ × ℂ), V ≤ chartSource ψ → V ≤ regOpens → ∀ x y,
      r V x y → r' (chartImage ψ V) (ψ x) (ψ y))
    {U : Opens (ℝ × ℂ)} (hU : U ≤ chartSource ψ) {c : ℝ → ℝ × ℂ} (hc : FromLine r U c x y) :
    FromLine r' (chartImage ψ U) (fun t => ψ (c t)) (ψ x) (ψ y) where
  cont := ψ.continuousOn.comp hc.cont fun t ht => by
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0, hc.left]; exact hU hc.mem
    · exact hU ((hc.curve t ⟨h0, ht.2⟩).mem t ⟨le_rfl, ht.2⟩).1
  left := by rw [hc.left]
  right := by rw [hc.right]
  mem := mem_chartImage_of_mem (hU hc.mem) hc.mem
  curve s hs := h.curve hr' hpush hU (hc.curve s hs)

theorem RegularPush.le (h : RegularPush β β' ψ) {U : Opens (ℝ × ℂ)} (hU : U ≤ chartSource ψ)
    (hxy : (causality β).le U x y) : (causality β').le (chartImage ψ U) (ψ x) (ψ y) := by
  have hxU : x ∈ U := (causality β).le_mem_left hxy
  by_cases hx : x ∈ axis
  · rcases (le_iff_fromLine hx).1 hxy with ⟨-, rfl⟩ | ⟨c, hc⟩
    · exact (causality β').le_refl (mem_chartImage_of_mem (hU hxU) hxU)
    · exact (le_iff_fromLine ((h.axis_iff x (hU hxU)).1 hx)).2
        (Or.inr ⟨_, h.fromLine (Precausality.isRelFamily_le _) h.push_le hU hc⟩)
  · exact (causality β').le_mono (chartImage_mono inf_le_left)
      (h.push_le _ (inf_le_left.trans hU) inf_le_right _ _ ((le_iff_of_regular hx).1.1 hxy))

theorem RegularPush.lt (h : RegularPush β β' ψ) {U : Opens (ℝ × ℂ)} (hU : U ≤ chartSource ψ)
    (hxy : (causality β).lt U x y) : (causality β').lt (chartImage ψ U) (ψ x) (ψ y) := by
  have hxU : x ∈ U := (causality β).lt_mem_left hxy
  by_cases hx : x ∈ axis
  · obtain ⟨c, hc⟩ := (lt_iff_fromLine hx).1 hxy
    exact (lt_iff_fromLine ((h.axis_iff x (hU hxU)).1 hx)).2
        ⟨_, h.fromLine (Precausality.isRelFamily_lt _) h.push_lt hU hc⟩
  · exact (causality β').lt_mono (chartImage_mono inf_le_left)
      (h.push_lt _ (inf_le_left.trans hU) inf_le_right _ _ ((le_iff_of_regular hx).2.1 hxy))

theorem chartImage_symm_chartImage {U : Opens (ℝ × ℂ)} (hU : U ≤ chartSource ψ) :
    chartImage ψ.symm (chartImage ψ U) = U := by
  apply SetLike.coe_injective
  ext w
  constructor
  · rintro ⟨_, ⟨-, ⟨v, ⟨hv, hvU⟩, rfl⟩⟩, rfl⟩
    rw [ψ.left_inv hv]; exact hvU
  · intro hw
    exact ⟨ψ w, ⟨ψ.map_source (hU hw), w, ⟨hU hw, hw⟩, rfl⟩, ψ.left_inv (hU hw)⟩

theorem chartImage_le_target {U : Opens (ℝ × ℂ)} : chartImage ψ U ≤ chartSource ψ.symm := by
  rintro _ ⟨w, ⟨hw, -⟩, rfl⟩
  exact ψ.map_source hw

/-- A homeomorphism of open subsets which carries the relations of the regular parts both ways is
an isomorphism of topological spacetimes: **the causality at the line is determined by that of the
regular part**. -/
theorem chartIso_of_regularPush (h : RegularPush β β' ψ) (h' : RegularPush β' β ψ.symm) :
    ChartIso (causality β) (causality β') ψ := by
  intro U hU x hx y hy
  refine ⟨⟨h.le hU, fun hxy => ?_⟩, ⟨h.lt hU, fun hxy => ?_⟩⟩
  · have := h'.le chartImage_le_target hxy
    rwa [chartImage_symm_chartImage hU, ψ.left_inv (hU hx), ψ.left_inv (hU hy)] at this
  · have := h'.lt chartImage_le_target hxy
    rwa [chartImage_symm_chartImage hU, ψ.left_inv (hU hx), ψ.left_inv (hU hy)] at this

end Iso

end Misner

end Causal
