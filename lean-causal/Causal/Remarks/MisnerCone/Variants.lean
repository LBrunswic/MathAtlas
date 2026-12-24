import Causal.Remarks.MisnerCone.Structure

/-!
# Two readings of the construction: a past half-plane, and another extension of the causality

**No label is certified here**; assembled and scoped in
`Causal.Remarks.MisnerCone`.
Cited, unmarked: `cexemple:misner_tarentin` — `ETT.tex:1368`.

* `thesis_misner_past`, `dual_not_tarentin`: the thesis does not say on which side in time of its
  edge the half-plane `Π` lies. In the past, the gluing is the time reversal of a Misner cone: a
  singular point has no future, and the spacetime is still not tarentin. « Every causal curve
  issued from a singular point is future directed » (`ETT.tex:1370`) says that `Π` is in the
  future of `Δ`.
* `slideCausality_tarentin`: a causality on the cone which agrees with `causality β` in every open
  subset of the regular part, in which a singular point has a past, and which is tarentin. The
  causality of the regular part has several extensions; the one of the text is that of the causal
  curves of the flat structure.

Target `T-loc-misner-cone`. Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via
`lakefile.toml`.
-/

namespace Causal

open Set Filter Topology TopologicalSpace Complex
open scoped Real

namespace Misner

open E0 (rad rad_nonneg rad_eq_zero rad_pos continuous_rad axis Polar polar_arg nullToMink)

variable {β : ℝ} [Fact (0 < β)]

/-! ### The half-plane in the past of its edge -/

/-- **`Π` in the past of `Δ`**: the glued polytope is the time reversal of a Misner cone: through a
homeomorphism `φ` onto the cone, a point of the polytope is `g (- D_θ(φ[p]))`. -/
theorem thesis_misner_past {p₀ v u : Minkowski 2} (hv : 0 < Flat.minkQ v) (hu : Flat.minkQ u < 0)
    (hu0 : u.1 < 0) {γ : Flat.isom 2} (hγ : ∀ m ∈ edge p₀ v, γ • m = m) (hγ1 : γ ≠ 1) :
    ∃ (β : ℝ) (_ : Fact (0 < β)) (g : Flat.isom 2)
      (φ : Glued (halfPlane p₀ v u) γ ≃ₜ MisnerCone β),
      (∀ p : polytope (halfPlane p₀ v u) γ, ∃ θ ∈ Icc 0 (2 * π), Polar (φ (Quot.mk _ p)) θ ∧
        (p : Minkowski 2) = g • (-nullToMink (lift β (φ (Quot.mk _ p)) θ))) ∧
      ∀ p : polytope (halfPlane p₀ v u) γ,
        (p : Minkowski 2) ∈ edge p₀ v ↔ φ (Quot.mk _ p) ∈ axis := by
  obtain ⟨g, ε, β, hβ, hε, h⟩ := exists_presents hv hu hγ hγ1
  haveI : Fact (0 < β) := ⟨hβ⟩
  obtain rfl : ε = -1 := by
    rcases hε with ⟨-, h1⟩ | ⟨h1, -⟩
    · exact absurd hu0 (not_lt.2 h1.le)
    · exact h1
  obtain ⟨φ, -, h2, h3, -⟩ := h.exists_homeomorph
  refine ⟨β, ⟨hβ⟩, g, φ, fun p => ?_, h3⟩
  obtain ⟨θ, hθ, hp, he⟩ := h2 p
  exact ⟨θ, hθ, hp, by rw [he]; simp⟩

/-- With the reversed time orientation a singular point has no **future**, and the spacetime is
still not tarentin. -/
theorem dual_not_tarentin : (∀ p ∈ axis, (causality β).dual.Jplus ⊤ {p} = {p}) ∧
    ¬ (causality β).dual.Tarentin :=
  ⟨fun _ hp => Jminus_axis hp trivial, fun h => not_tarentin (Causality.dual_tarentin.1 h)⟩

/-! ### Another extension of the causality of the regular part -/

section Slide

variable {U V : Opens (ℝ × ℂ)} {x y z : ℝ × ℂ}

/-- `x` and `y` are on the line, `y` does not precede `x` on it, and the segment is in `U`. -/
def Slide (U : Opens (ℝ × ℂ)) (x y : ℝ × ℂ) : Prop :=
  x ∈ axis ∧ y ∈ axis ∧ x.1 ≤ y.1 ∧ ∀ t ∈ Icc x.1 y.1, ((t, (0 : ℂ)) : ℝ × ℂ) ∈ U

theorem Slide.left_mem (h : Slide U x y) : x ∈ U := by
  have := h.2.2.2 x.1 ⟨le_rfl, h.2.2.1⟩
  rwa [show ((x.1, (0 : ℂ)) : ℝ × ℂ) = x from Prod.ext rfl h.1.symm] at this

theorem Slide.right_mem (h : Slide U x y) : y ∈ U := by
  have := h.2.2.2 y.1 ⟨h.2.2.1, le_rfl⟩
  rwa [show ((y.1, (0 : ℂ)) : ℝ × ℂ) = y from Prod.ext rfl h.2.1.symm] at this

theorem Slide.trans (h : Slide U x y) (h' : Slide U y z) : Slide U x z :=
  ⟨h.1, h'.2.1, h.2.2.1.trans h'.2.2.1, fun t ht => by
    rcases le_total t y.1 with h1 | h1
    · exact h.2.2.2 t ⟨ht.1, h1⟩
    · exact h'.2.2.2 t ⟨h1, ht.2⟩⟩

variable (β) in
/-- `≤'_U`: slide along the line, then follow a causal curve of the Misner cone. -/
def SLe (U : Opens (ℝ × ℂ)) (x y : ℝ × ℂ) : Prop :=
  (causality β).le U x y ∨ ∃ p, Slide U x p ∧ (causality β).le U p y

theorem SLe.of_slide (h : Slide U x y) : SLe β U x y :=
  Or.inr ⟨y, h, (causality β).le_refl h.right_mem⟩

theorem SLe.trans (h₁ : SLe β U x y) (h₂ : SLe β U y z) : SLe β U x z := by
  rcases h₁ with h₁ | ⟨p, hp, h₁⟩ <;> rcases h₂ with h₂ | ⟨q, hq, h₂⟩
  · exact Or.inl ((causality β).le_trans h₁ h₂)
  · rw [eq_of_le_axis hq.1 h₁]; exact Or.inr ⟨q, hq, h₂⟩
  · exact Or.inr ⟨p, hp, (causality β).le_trans h₁ h₂⟩
  · rw [eq_of_le_axis hq.1 h₁] at hp; exact Or.inr ⟨q, hp.trans hq, h₂⟩

variable (β) in
/-- The precausality of the slides. -/
def slidePre : Precausality (MisnerCone β) where
  le := SLe β
  lt := (causality β).lt
  le_mem_left h := by
    rcases h with h | ⟨p, hp, -⟩
    · exact (causality β).le_mem_left h
    · exact hp.left_mem
  le_mem_right h := by
    rcases h with h | ⟨p, -, h⟩ <;> exact (causality β).le_mem_right h
  lt_mem_left := (causality β).lt_mem_left
  lt_mem_right := (causality β).lt_mem_right
  le_refl hx := Or.inl ((causality β).le_refl hx)
  le_trans := SLe.trans
  lt_trans := (causality β).lt_trans
  le_mono hVU _ _ h := by
    rcases h with h | ⟨p, hp, h⟩
    · exact Or.inl ((causality β).le_mono hVU h)
    · exact Or.inr ⟨p, ⟨hp.1, hp.2.1, hp.2.2.1, fun t ht => hVU (hp.2.2.2 t ht)⟩,
        (causality β).le_mono hVU h⟩
  lt_mono := (causality β).lt_mono

theorem slide_curve (h : Slide U x y) :
    ∃ c : ℝ → ℝ × ℂ, CurveOn (slidePre β).le U c 0 1 ∧ c 0 = x ∧ c 1 = y := by
  have hc : Continuous fun t : ℝ => ((x.1 + t * (y.1 - x.1), (0 : ℂ)) : ℝ × ℂ) := by fun_prop
  have hd := sub_nonneg.2 h.2.2.1
  refine ⟨fun t => (x.1 + t * (y.1 - x.1), 0), ⟨fun t ht => ?_, fun t ht N _ htN => ?_⟩,
    Prod.ext (by simp) h.1.symm, Prod.ext (by simp) h.2.1.symm⟩
  · exact h.2.2.2 _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (N.isOpen.preimage hc) t htN
    refine ⟨t - δ, t + δ, by linarith, by linarith, fun s hs s' hs' h1 h2 h3 => SLe.of_slide ?_⟩
    refine ⟨rfl, rfl, by simp only; nlinarith, fun r hr => ?_⟩
    simp only at hr
    rcases hd.eq_or_lt with h0 | h0
    · have hr' : r = x.1 + s * (y.1 - x.1) := by
        rw [← h0] at hr ⊢
        linarith [hr.1, hr.2]
      rw [hr']
      exact hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    · have hmem := hball (show (r - x.1) / (y.1 - x.1) ∈ Metric.ball t δ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have e1 : s ≤ (r - x.1) / (y.1 - x.1) := by rw [le_div_iff₀ h0]; linarith [hr.1]
        have e2 : (r - x.1) / (y.1 - x.1) ≤ s' := by rw [div_le_iff₀ h0]; linarith [hr.2]
        constructor <;> linarith)
      have e3 : x.1 + (r - x.1) / (y.1 - x.1) * (y.1 - x.1) = r := by field_simp; ring
      have hmem' : ((x.1 + (r - x.1) / (y.1 - x.1) * (y.1 - x.1), (0 : ℂ)) : ℝ × ℂ) ∈ N := hmem
      rwa [e3] at hmem'

variable (β) in
/-- **Another causality on the Misner cone**: the causality of the cone with the line made causal.
-/
def slideCausality : Causality (MisnerCone β) where
  toPrecausality := slidePre β
  le_of_lt h := Or.inl ((causality β).le_of_lt h)
  isOpen_lt_right := (causality β).isOpen_lt_right
  isOpen_lt_left := (causality β).isOpen_lt_left
  glues := (slidePre β).glues_of_curves (fun U x y h => by
      have hle : ∀ p q, (causality β).le U p q →
          ∃ c : ℝ → ℝ × ℂ, CurveOn (slidePre β).le U c 0 1 ∧ c 0 = p ∧ c 1 = q := fun p q h => by
        obtain ⟨c, hc, h0, h1⟩ := exists_curveOn_cle h
        exact ⟨c, hc.imp fun _ _ _ h => Or.inl h, h0, h1⟩
      rcases h with h | ⟨p, hp, h⟩
      · exact hle x y h
      · obtain ⟨c₁, hc₁, h0, h1⟩ := slide_curve hp
        obtain ⟨c₂, hc₂, h2, h3⟩ := hle p y h
        obtain ⟨c, hc, h4, h5⟩ := CurveOn.exists_concat (slidePre β).isRelFamily_le hc₁ hc₂
          (h1.trans h2.symm)
        exact ⟨c, hc, h4.trans h0, h5.trans h3⟩)
    fun _ _ _ h => exists_curveOn_clt h

omit [Fact (0 < β)] in
/-- Points off the line have a chronological past in each of their neighbourhoods; every point has
a chronological future in each of its neighbourhoods. -/
theorem exists_lt_near (x : ℝ × ℂ) {N : Set (ℝ × ℂ)} (hN : N ∈ 𝓝 x) :
    (∃ q ∈ N, Lt β x q) ∧ (x ∉ axis → ∃ p ∈ N, Lt β p x) := by
  have key : ∀ σ : ℝ, 0 ≤ rad x + σ → Polar ((x.1, ((rad x + σ : ℝ) : ℂ) *
      cexp ((arg x.2 : ℝ) * I)) : ℝ × ℂ) (arg x.2) ∧
      rad ((x.1, ((rad x + σ : ℝ) : ℂ) * cexp ((arg x.2 : ℝ) * I)) : ℝ × ℂ) = rad x + σ :=
    fun σ hσ => by
      have h1 : rad ((x.1, ((rad x + σ : ℝ) : ℂ) * cexp ((arg x.2 : ℝ) * I)) : ℝ × ℂ) =
          rad x + σ := by
        show ‖((rad x + σ : ℝ) : ℂ) * cexp ((arg x.2 : ℝ) * I)‖ = _
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hσ]
      exact ⟨by unfold E0.Polar; rw [h1], h1⟩
  have hc : Continuous fun σ : ℝ => ((x.1, ((rad x + σ : ℝ) : ℂ) * cexp ((arg x.2 : ℝ) * I)) :
      ℝ × ℂ) := by fun_prop
  have h0 : ((x.1, ((rad x + 0 : ℝ) : ℂ) * cexp ((arg x.2 : ℝ) * I)) : ℝ × ℂ) = x := by
    refine Prod.ext rfl ?_
    rw [add_zero]; exact (polar_arg x).symm
  have hev : ∀ᶠ σ in 𝓝 (0 : ℝ), ((x.1, ((rad x + σ : ℝ) : ℂ) * cexp ((arg x.2 : ℝ) * I)) :
      ℝ × ℂ) ∈ N := hc.continuousAt.eventually (by beta_reduce; rw [h0]; exact hN)
  have hx := rad_nonneg x
  constructor
  · obtain ⟨σ, h1, h2⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have h2 : 0 < σ := h2
    obtain ⟨h3, h4⟩ := key σ (by linarith)
    refine ⟨_, h1, lt_iff_closed.2 ⟨_, _, polar_arg x, h3, ?_, ?_⟩⟩
    · rw [h4]; linarith
    · rw [h4]; simp only [sub_self, mul_zero, Real.cosh_zero]; nlinarith
  · intro hxa
    have hr := rad_pos.2 hxa
    obtain ⟨σ, h1, h2⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT (neg_lt_zero.2 hr))).exists
    obtain ⟨h3, h4⟩ := key σ (by linarith [h2.1])
    refine ⟨_, h1, lt_iff_closed.2 ⟨_, _, h3, polar_arg x, ?_, ?_⟩⟩
    · rw [h4]; linarith [h2.2]
    · rw [h4]; simp only [sub_self, mul_zero, Real.cosh_zero]; nlinarith [h2.2]

variable (β) in
/-- **The causality of the regular part does not determine its extension to the line**: this other
causality agrees with the one of the Misner cone in every open subset of the regular part, singular
points have a past in it, and it is tarentin. So « the causality extends to all of `M` »
(`ETT.tex:1370`) is a statement about the extension by the causal curves of the flat structure. -/
theorem slideCausality_tarentin :
    (∀ V : Opens (ℝ × ℂ), V ≤ regOpens → ∀ x y,
      ((slideCausality β).le V x y ↔ (causality β).le V x y) ∧
        ((slideCausality β).lt V x y ↔ (causality β).lt V x y)) ∧
    (∀ x ∈ axis, (slideCausality β).Jminus ⊤ {x} ≠ {x}) ∧ (slideCausality β).Tarentin := by
  refine ⟨fun V hV x y => ⟨⟨fun h => ?_, Or.inl⟩, Iff.rfl⟩, fun x hx h => ?_, fun x N hN => ?_⟩
  · rcases h with h | ⟨p, hp, -⟩
    · exact h
    · exact absurd hp.1 (hV hp.left_mem)
  · have h1 : ((x.1 - 1, 0) : ℝ × ℂ) ∈ (slideCausality β).Jminus ⊤ {x} :=
      Precausality.mem_Jminus_singleton.2
        (SLe.of_slide ⟨rfl, hx, by simp, fun _ _ => trivial⟩)
    rw [h] at h1
    have := congrArg Prod.fst (mem_singleton_iff.1 h1)
    simp at this
  · obtain ⟨⟨q, hqN, hxq⟩, hpast⟩ := exists_lt_near (β := β) x hN
    have hq : x ∈ (causality β).Iminus ⊤ {q} :=
      Precausality.mem_Iminus_singleton.2 (lt_top_iff.2 hxq)
    have hqo : IsOpen ((causality β).Iminus ⊤ {q}) := (causality β).isOpen_Iminus
    by_cases hx : x ∈ axis
    · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hN
      have hx0 : x.2 = 0 := hx
      refine ⟨(x.1 - δ / 2, 0), hball ?_, q, hqN, ?_⟩
      · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, hx0, dist_self,
          show x.1 - δ / 2 - x.1 = -(δ / 2) by ring, abs_neg, abs_of_pos (by linarith)]
        exact ⟨by linarith, hδ⟩
      · refine interior_maximal (t := (causality β).Iminus ⊤ {q} ∩ {w | x.1 - δ / 2 < w.1})
          (fun w hw => ?_) (hqo.inter (isOpen_lt continuous_const continuous_fst))
          ⟨hq, show x.1 - δ / 2 < x.1 by linarith⟩
        refine (slideCausality β).mem_diamond.2 ⟨Or.inr ⟨(w.1, 0), ?_, ?_⟩,
          Or.inl ((causality β).le_of_lt (Precausality.mem_Iminus_singleton.1 hw.1))⟩
        · exact ⟨rfl, rfl, le_of_lt hw.2, fun _ _ => trivial⟩
        · rw [le_top_iff, le_axis_iff rfl]
          simpa using rad_nonneg w
    · obtain ⟨p, hpN, hpx⟩ := hpast hx
      refine ⟨p, hpN, q, hqN, ?_⟩
      refine interior_maximal (t := (causality β).Iminus ⊤ {q} ∩ (causality β).Iplus ⊤ {p})
        (fun w hw => ?_) (hqo.inter (causality β).isOpen_Iplus)
        ⟨hq, Precausality.mem_Iplus_singleton.2 (lt_top_iff.2 hpx)⟩
      exact (slideCausality β).mem_diamond.2
        ⟨Or.inl ((causality β).le_of_lt (Precausality.mem_Iplus_singleton.1 hw.2)),
          Or.inl ((causality β).le_of_lt (Precausality.mem_Iminus_singleton.1 hw.1))⟩

end Slide

end Misner

end Causal
