import GX.BBS.AdSGeneralBTZ
import GX.BBS.AdjoinLines
import GX.BBS.BigBangFuture
import GX.BBS.CTCMisnerLine
import GX.BBS.ClassisingPrinted
import GX.BBS.CollisionCauchy
import GX.BBS.DualDomain
import GX.BBS.GottBlackHole
import GX.BBS.KStructureGlue
import GX.BBS.LinkDeterminesDescent
import GX.BBS.PositiveRelative
import GX.BBS.VertexGermSuspension
import GX.BBS.WhiteBlackCut

/-!
# Two particles, a black hole and a closed time-like curve: a singular AdS spacetime with three singular lines, all causal, that extends the collision of two massive particles beyond a part of its future BTZ-like line

Research target `T-bbs-three-lines-ccc` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N76 § 3; OQ-212). Paper `colI_v1.tex` l.1393–1402, `bbsrem:kind_singularity_appears_several`. **No label is marked**: SCOPE (a), (b). 0 `sorry`, standard axioms only.

> In our terminology, these spacetimes contains three singularities: a pair of light-like or time-like positive singular lines, and a BTZ-like future singularity. These examples shows that even if all the singular lines are causal, in the sense of Definition \ref{def:Hcausal}, a singular spacetime may exhibit big CCC due to a more global phenomenon. (l.1399–1402)

## The spacetime

`e(Σ)`, `Σ` the double of a triangle with vertices `v₀ ∈ dS²`, `v₁, v₂ ∈ ℍ²₋`, is the collision of `GX.GottHole.HoleTriangle.collision`: two massive particles, an interaction, a future BTZ-like line; no closed causal curve in its regular part.
Near a point of the BTZ-like line it is the static BTZ black hole `E/⟨γ₀⟩`, `E = {t > |y₂|}` in the quadric `X₋₁`, `γ₀` a boost of the plane `(t, y₂)`. The group `⟨γ₀⟩` also acts freely and properly on `{t > y₂}`, larger than `E`, as in Misner's universe; beyond the horizon `t + y₂ = 0` its orbits are time-like.
We take away the part `r ≥ 1` of the BTZ-like line and glue, near `r = 2`, a piece of `{t > y₂}/⟨γ₀⟩` along the part of `E/⟨γ₀⟩` that both contain. The closed curve is `s ↦ (−√2; −sinh ζs, 0, −cosh ζs)`, an orbit of the one-parameter group of `γ₀`.

It is no Hausdorff extension with the whole line (by hand): the points of the horizon and the point of the line of the same abscissa `y₁` are not separated. So the end of the line goes, and « three lines » stays true.

## Main declarations (namespace `GX.BTZExtension`)

* **`three_lines`**, for every triangle `T`: a connected singular AdS spacetime `N`, with an isometric embedding `i` of `e(Σ) ∖ {[v₀, r] : r ≥ 1}`. The singular set of `N` is an interaction `p` and three disjoint singular lines; every singular line is in one of them. Two are time-like, of cone angles `2α₁, 2α₂ < 2π`, the third is future BTZ-like, and the three are causal (`IsCausalLine`: the word of `bbsdef:Hcausal`, a condition on the link, neither Misner nor of degree `≥ 4`; the BTZ-like line is space-like, and causal in this sense).
  The open set `i(…)` contains the three lines, and no closed causal curve without singular point stays in it. `N` has a closed time-like curve, disjoint from `i(…)`, and in the future of a point of `i(…)`. Instance of `T`: `nonempty_holeTriangle`.
* **`exists_extension`**, the general form: `M` any singular AdS spacetime, `x` a point of a future BTZ-like line, `F ⊂ M` closed, equal to the singular set near `x`, `M ∖ F` connected. Then `M ∖ F` embeds in a connected singular AdS spacetime with no other singular point and a closed time-like curve.
* The gluing: `Datum`, `exists_datum`, `Datum.Space`, `Datum.str`; Hausdorff: `Datum.t2Space`; the curves: `Dom.loop`, `Dom.fall`.
* The extension: `Dom` (`{t > y₂}`), `Quo` (its quotient), `inQuo` (the black hole `ℬ ∖ (c ∪ c₊)` in it), `isIso_inQuo`.
* The link: `exists_kSusp_isIso_move` (the κ-suspensions of a circle and of its image by an element of `SO₀(1,2)` are isomorphic), `exists_isBTZLine_of_btzFuture` (every link of type `btzFuture` may be taken at `(0; 1, 0)` with a boost as holonomy).
* Near the line: `exists_box`.

## Hypothesis checklist

| l.1399–1402 | here |
|---|---|
| « a pair of light-like or time-like […] singular lines » | ⚠ time-like only: SCOPE (b) |
| « positive » | ✓ for time-like lines: cone angle `< 2π` |
| « and a BTZ-like future singularity » | ✓ one line, of which `N` has the part `r < 1` |
| « all the singular lines are causal, in the sense of Definition » | ✓ `GX.GammaLinkCircle.IsCausalLine` |
| « a singular spacetime may exhibit […] CCC » | ✓ a closed time-like curve of the regular part, in the future of a regular point of `i(…)` |
| « big », « a more global phenomenon » | ⚠ reading: the curve does not meet `i(…)`, an open set that contains the lines, and no such curve stays in `i(…)`; it comes from the extension beyond the BTZ-like line, not from the particles: SCOPE (d) |

## SCOPE (disclosed)

* **(a) Not the spacetimes of [matschull].** He treats light-like particles by an exact solution, massive ones by « general arguments ». On PDF p.25 the closed curves are, first, in the spacetimes where the particles do not collide, which have no singularity like that of the black hole; then he says that the black hole spacetime has an extension beyond the future singularity, « very similar to the Misner universe », with closed time-like curves.
  `N` is built after this second sentence, for the massive pair. He gives no details, and that his extension is this one is not claimed. On his page the closed curves come only with the extension, and `collision` proves the same here.
  For massive particles he finds a fourth singular line, a past singularity from which they come (PDF p.24); `e(Σ)`, where `x₀ > −1`, stops before it.
* **(b) The light-like pair is not here.** It is in `GX.BBS.PhotonThreeLines` (`GX.PhotonPair.PhotonTriangle.three_lines`), by `exists_extension`; its HS-sphere is in `GX.BBS.PhotonPair`, its collision in `GX.BBS.PhotonPairHole`. « Positive » is there `IsPositiveGlue`, as the author means it (OQ-179, DEC-388).
* **(c) What is made for the purpose.** That only a piece of `{t > y₂}/⟨γ₀⟩` is glued, and that the line is cut at `r = 1`. `N` is not maximal, and nothing is said of the points where the piece ends.
* **(d) What the curve is owed to**: the future BTZ-like line alone. `exists_extension` asks for no particle, and applies to the static black hole `ℬ`; the particles enter only because they form such a line. By hand: in the regular part the curve is freely homotopic to a loop around this line, which is also a loop around the two particles, so its holonomy is the product of theirs, a boost of rapidity `2ℓ`.
* **(e)** « In the past of the collision », for the particles, is in `collision`, not restated for `N`. Curves through singular points are not treated.
* **(f) Not here**: that every singular AdS spacetime with a regular point has one with the same singular lines and a closed time-like curve. Without « connected » the disjoint union with `X₋₁` does it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal (`Causal.Pushout`) through `GX.BBS.KStructureGlue`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Real NNReal

namespace GX

namespace BTZExtension

open AdSCover SingularChartStructure

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The link of a future BTZ-like line, moved to the base point of record -/

section Move

variable {L : Type} [TopologicalSpace L] {C C' : GammaLinkCircle L}

/-- **The κ-suspensions of a circle and of its image by a move are isomorphic**, vertex to vertex: `[σ, r] ↦ [σ, ‖B p‖ r]`. -/
theorem exists_kSusp_isIso_move (Δ : C.DevData) {B : Causal.Flat.lorentz 2} {hB : B • C.pt = C'.pt}
    (h : C.IsIsoVia C' B hB (Homeomorph.refl L)) : ∃ Φ : Susp (BiSusp L) ≃ₜ Susp (BiSusp L),
      (∀ z, Φ z ∈ (Susp.O : Set (Susp (BiSusp L))) ↔ z ∈ (Susp.O : Set (Susp (BiSusp L)))) ∧
      ∀ κ : ℝ, (Δ.liftedSusp.kSuspStructure κ).IsIso ((Δ.move h).liftedSusp.kSuspStructure κ) Φ.toOpenPartialHomeomorph := by
  set c₀ : ℝ := ‖(B : 𝕄 ≃ₗ[ℝ] 𝕄) C.pt‖ with hc₀
  have hc : 0 < c₀ := norm_apply_pos B C.pt
  set ρ : BiSusp L → ℝ≥0 := fun _ => c₀.toNNReal
  have hscaled : Δ.liftedSusp.IsScaledLiftedIso (Δ.move h).liftedSusp (Homeomorph.refl _) ρ := by
    refine ⟨fun x => Iff.rfl, fun x hx e he hxe e' he' hxe' => ?_⟩
    obtain ⟨c, W, hW, hl, rfl⟩ := he
    obtain ⟨c', W', hW', hl', rfl⟩ := he'
    obtain ⟨q, hq, rfl⟩ := hxe
    obtain ⟨q', hq'1, hq'2⟩ := hxe'
    have hqe : q' = q := BiSusp.mk'_injOn_regSet ⟨trivial, hq'1.2⟩ ⟨trivial, hq.2⟩ hq'2
    rw [hqe] at hq'1
    obtain ⟨s, hs, A, hA⟩ := hl q.1 hq.1
    obtain ⟨s', hs', A', hA'⟩ := hl' q.1 hq'1.1
    have hss : Δ.E s' = Δ.E s := by rw [hs]; exact hs'
    obtain ⟨n, hn⟩ := Δ.periodic.fiber s s' hss.symm
    set M : Causal.Flat.lorentz 2 := (A' : Causal.Flat.lorentz 2) * B *
      ((Δ.hol ^ n : GammaP C.pt) : Causal.Flat.lorentz 2) * ((A⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2)
    have hMp : (M : 𝕄 ≃ₗ[ℝ] 𝕄) C.pt = c₀ • (C'.pt : 𝕄) := by
      simp only [M, lorentz_mul_apply]
      rw [gammaP_coe_apply_pt, gammaP_coe_apply_pt, apply_eq_norm_smul_of_smul_eq hB, map_smul,
        gammaP_coe_apply_pt]
    have hev : ∀ᶠ s'' in 𝓝 s, W' (Δ.E s'') = c₀⁻¹ • (M : 𝕄 ≃ₗ[ℝ] 𝕄) (W (Δ.E s'')) := by
      have hA'' : ∀ᶠ s'' in 𝓝 s, W' (Δ.E (s'' + n)) =
          ((A' : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) ((Δ.move h).vlift (s'' + n)) := by
        have ht : Tendsto (fun s'' => s'' + (n : ℝ)) (𝓝 s) (𝓝 s') := by
          rw [hn]
          exact (continuous_add_const _).tendsto s
        exact ht.eventually hA'
      filter_upwards [hA, hA''] with s'' h1 h2
      rw [show W' (Δ.E s'') = W' (Δ.E (s'' + n)) by rw [Δ.periodic.add_int], h2]
      show ((A' : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (c₀⁻¹ • (B : 𝕄 ≃ₗ[ℝ] 𝕄)
        (Δ.vlift (s'' + n))) = _
      rw [Δ.vlift_add_int n s'', h1, map_smul]
      congr 1
      simp only [M, lorentz_mul_apply]
      rw [gammaP_coe_inv_apply]
    have hevσ : ∀ᶠ σ'' in 𝓝 q.1, W' σ'' = c₀⁻¹ • (M : 𝕄 ≃ₗ[ℝ] 𝕄) (W σ'') := by
      rw [← hs]
      exact Δ.eventually_of_eventually_E hev
    refine ⟨M, ?_⟩
    rw [BiSusp.nhds_mk ⟨trivial, hq.2⟩, eventually_map]
    filter_upwards [continuous_fst.continuousAt.eventually hevσ] with q'' h2
    show ((c₀.toNNReal : ℝ≥0) : ℝ) • arcVec C'.pt (W' q''.1) q''.2 = (M : 𝕄 ≃ₗ[ℝ] 𝕄) (arcVec C.pt (W q''.1) q''.2)
    rw [Real.coe_toNNReal _ hc.le, h2]
    simp only [arcVec, map_add, map_smul, hMp, smul_add, smul_smul]
    congr 2
    · ring
    · field_simp
  have hp : 0 < c₀.toNNReal := Real.toNNReal_pos.2 hc
  refine ⟨_, fun z => ?_, fun κ => hscaled.kSusp_isIso κ continuous_const hp (fun _ => le_rfl) fun _ => le_rfl⟩
  obtain ⟨q, rfl⟩ := Susp.mk_surjective z
  show ρ q.1 * q.2 = 0 ↔ q.2 = 0
  rw [mul_eq_zero, or_iff_right hp.ne']

/-- **A point of a future BTZ-like line has a link of record**: at the base point `(0; 1, 0)`, with a boost of rapidity `± ζ`, `ζ > 0`, as holonomy. -/
theorem exists_isBTZLine_of_btzFuture {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {x : M} {Δ : C.DevData}
    (h : A.IsSingLinePointVia x Δ) (hC : C.HasType .btzFuture) :
    ∃ (C' : GammaLinkCircle L) (Δ' : C'.DevData) (ζ : ℝ), 0 < ζ ∧ Δ'.IsBTZLine (-1) ζ ∧ A.IsSingLinePointVia x Δ' := by
  have hq : 0 < Causal.Flat.minkQ (C.pt : 𝕄) := PrintedCut.pt_mem hC
  set m : ℝ := √(Causal.Flat.minkQ (C.pt : 𝕄)) with hm
  have hm0 : 0 < m := Real.sqrt_pos.2 hq
  have hu : Causal.Flat.minkQ (m⁻¹ • (C.pt : 𝕄)) = 1 := by
    rw [Causal.Flat.minkQ_smul, inv_pow, hm, Real.sq_sqrt hq.le, inv_mul_cancel₀ hq.ne']
  obtain ⟨A₀, hA₀⟩ := exists_lorentz_spaceUnit hu
  have he : ((0 : ℝ), eSp 0) = (mink3 0 1 0 : 𝕄) := by
    refine Prod.ext rfl ?_
    ext i; fin_cases i <;> simp [eSp, mink3]
  rw [he] at hA₀
  have hB : ((A₀⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (C.pt : 𝕄) = m • mink3 0 1 0 := by
    rw [show (C.pt : 𝕄) = m • (A₀ : 𝕄 ≃ₗ[ℝ] 𝕄) (mink3 0 1 0) by rw [hA₀, smul_smul, mul_inv_cancel₀ hm0.ne', one_smul],
      map_smul, lorentz_inv_apply]
  have hpt : (A₀⁻¹ : Causal.Flat.lorentz 2) • C.pt = SingularHSStructure.isoBasePt := by
    apply Subtype.ext
    rw [coe_hs_smul, hB, norm_smul, Real.norm_of_nonneg hm0.le,
      show ‖(mink3 0 1 0 : 𝕄)‖ = 1 from norm_raySphere SingularHSStructure.isoBasePt, mul_one, smul_smul, inv_mul_cancel₀ hm0.ne', one_smul]
    rfl
  set C' := C.moveBy A₀⁻¹
  have hC' : C'.HasType .btzFuture := (C.isIsoVia_moveBy A₀⁻¹).hasType hC
  set Δ' := Δ.move (C.isIsoVia_moveBy A₀⁻¹)
  have hpt' : C'.pt = SingularHSStructure.isoBasePt := hpt
  obtain ⟨c, hc⟩ := exists_boost_of_fix (A := ((Δ'.hol : GammaP C'.pt) : Causal.Flat.lorentz 2)) (by
    have h1 := gammaP_coe_apply_pt Δ'.hol
    have h2 : (C'.pt : 𝕄) = mink3 0 1 0 := congrArg Subtype.val hpt'
    rw [← h2]; exact h1)
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h1 : Δ'.hol = 1 := Subtype.ext (hc.trans (by
      refine Subtype.ext (LinearEquiv.ext fun v => ?_)
      exact adsBTZBoost_zero v))
    have h2 := Δ'.d_add_one 0
    rw [h1, one_smul] at h2
    have := (PrintedCut.d_injective_isOpenMap Δ' hC').1 h2
    norm_num at this
  obtain ⟨φ, hx, hO, hφ⟩ := h
  obtain ⟨Φ, hΦ, hiso⟩ := exists_kSusp_isIso_move Δ (C.isIsoVia_moveBy A₀⁻¹)
  refine ⟨C', Δ', |c|, abs_pos.2 hc0, ⟨Or.inr rfl, hpt', ?_, ?_⟩, φ.trans Φ.toOpenPartialHomeomorph, ?_, (hΦ _).2 hO, hφ.trans (hiso _)⟩
  · rw [adsBTZLineType, if_neg (by norm_num)]; exact hC'
  · rcases le_total 0 c with h | h
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h, one_mul]; exact hc⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h, neg_mul_neg, one_mul]; exact hc⟩
  · rw [OpenPartialHomeomorph.trans_source]; exact ⟨hx, trivial⟩

end Move

/-! ## 2. The extension of `E` beyond half of its horizons: `{t > y₂} ⊂ X₋₁` modulo `⟨γ₀⟩` -/

/-- `{t > y₂}` in the quadric `X₋₁`: a half space bounded by a null plane that `γ₀` preserves. It contains `E = {t > |y₂|}`. -/
def domOpens : Opens (kModel (-1) 2) :=
  ⟨{q | (q : KAmb 2).2.2 1 < (q : KAmb 2).2.1}, isOpen_lt
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
    (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))⟩

/-- `{t > y₂}`, on which `n ∈ ℤ` acts by `γ₀ⁿ`, `γ₀ = adsBTZGamma ζ`. -/
def Dom (_ζ : ℝ) : Type := domOpens

namespace Dom

variable {ζ : ℝ}

instance : TopologicalSpace (Dom ζ) := inferInstanceAs (TopologicalSpace domOpens)

/-- The point of the quadric. -/
def pt (q : Dom ζ) : kModel (-1) 2 := Subtype.val q

theorem pt_mem (q : Dom ζ) : q.pt ∈ domOpens := q.2

theorem ext {p q : Dom ζ} (h : p.pt = q.pt) : p = q := Subtype.ext h

theorem continuous_pt : Continuous (pt : Dom ζ → _) := continuous_subtype_val

/-- `x₀`. -/
def X (q : Dom ζ) : ℝ := (q.pt : KAmb 2).1
/-- `y₁`. -/
def Y (q : Dom ζ) : ℝ := (q.pt : KAmb 2).2.2 0
/-- `u = t − y₂ > 0`. -/
def U (q : Dom ζ) : ℝ := (q.pt : KAmb 2).2.1 - (q.pt : KAmb 2).2.2 1
/-- `v = t + y₂`, positive on `E`, zero on the horizon. -/
def V (q : Dom ζ) : ℝ := (q.pt : KAmb 2).2.1 + (q.pt : KAmb 2).2.2 1

theorem U_pos (q : Dom ζ) : 0 < q.U := sub_pos.2 q.pt_mem

theorem continuous_X : Continuous (X : Dom ζ → ℝ) := continuous_fst.comp (continuous_subtype_val.comp continuous_pt)
theorem continuous_Y : Continuous (Y : Dom ζ → ℝ) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
    (continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_pt)))
theorem continuous_U : Continuous (U : Dom ζ → ℝ) :=
  (continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_pt))).sub
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      (continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_pt))))

/-- The quadric in the coordinates `x₀, y₁, u, v`. -/
theorem quadric (q : Dom ζ) : q.X ^ 2 + q.U * q.V = 1 + q.Y ^ 2 := by
  have h := (mem_kModel_neg_one_two_iff (q.pt : KAmb 2)).1 q.pt.2
  rw [adsRad_sq_two] at h
  simp only [X, Y, U, V]; linarith

theorem ext_coords {p q : Dom ζ} (hX : p.X = q.X) (hY : p.Y = q.Y) (hU : p.U = q.U) : p = q := by
  have h1 := p.quadric
  have h2 := q.quadric
  rw [hX, hY, hU] at h1
  have hV : p.V = q.V := mul_left_cancel₀ q.U_pos.ne' (by linarith)
  refine ext (Subtype.ext (Prod.ext hX (Prod.ext ?_ ?_)))
  · simp only [U, V] at hU hV; linarith
  · ext i; fin_cases i
    · exact hY
    · simp only [U, V] at hU hV; simp only [Fin.mk_one, Fin.isValue]; linarith

theorem gamma_coords (c : ℝ) (q : KAmb 2) :
    ((adsBTZGamma c : KAmb 2 ≃ₗ[ℝ] KAmb 2) q).1 = q.1 ∧ ((adsBTZGamma c : KAmb 2 ≃ₗ[ℝ] KAmb 2) q).2.2 0 = q.2.2 0 ∧
      ((adsBTZGamma c : KAmb 2 ≃ₗ[ℝ] KAmb 2) q).2.1 - ((adsBTZGamma c : KAmb 2 ≃ₗ[ℝ] KAmb 2) q).2.2 1 =
        Real.exp (-c) * (q.2.1 - q.2.2 1) := by
  rw [adsBTZGamma_apply]
  refine ⟨rfl, by simp, ?_⟩
  have h := Real.cosh_sub_sinh c
  have h1 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1 := by simp
  simp only [PiLp.add_apply, PiLp.smul_apply, h1, smul_eq_mul]
  linear_combination (q.2.1 - q.2.2 1) * h

/-- `n ∈ ℤ` acts by `γ₀ⁿ`. -/
instance action (ζ : ℝ) : MulAction (Multiplicative ℤ) (Dom ζ) where
  smul n q := ⟨adsBTZGamma (n.toAdd * ζ) • q.pt, by
    have h := (gamma_coords (n.toAdd * ζ) q.pt).2.2
    have h1 : 0 < Real.exp (-(n.toAdd * ζ)) * ((q.pt : KAmb 2).2.1 - (q.pt : KAmb 2).2.2 1) := mul_pos (Real.exp_pos _) q.U_pos
    rw [← h] at h1
    exact sub_pos.1 h1⟩
  one_smul q := ext (by change adsBTZGamma (((1 : Multiplicative ℤ).toAdd : ℤ) * ζ) • q.pt = q.pt; simp [adsBTZGamma_zero])
  mul_smul a b q := ext (by
    change adsBTZGamma (((a * b).toAdd : ℤ) * ζ) • q.pt = adsBTZGamma (a.toAdd * ζ) • adsBTZGamma (b.toAdd * ζ) • q.pt
    rw [smul_smul, ← adsBTZGamma_add, toAdd_mul]; push_cast; rw [add_mul])

theorem pt_smul (n : Multiplicative ℤ) (q : Dom ζ) : (n • q).pt = adsBTZGamma (n.toAdd * ζ) • q.pt := rfl

theorem X_smul (n : Multiplicative ℤ) (q : Dom ζ) : (n • q).X = q.X := (gamma_coords _ _).1
theorem Y_smul (n : Multiplicative ℤ) (q : Dom ζ) : (n • q).Y = q.Y := (gamma_coords _ _).2.1
theorem U_smul (n : Multiplicative ℤ) (q : Dom ζ) : (n • q).U = Real.exp (-(n.toAdd * ζ)) * q.U := (gamma_coords _ _).2.2

instance : ContinuousConstSMul (Multiplicative ℤ) (Dom ζ) :=
  ⟨fun n => ((continuous_const_smul (adsBTZGamma (n.toAdd * ζ))).comp continuous_pt).subtype_mk _⟩

/-- The rapidity coordinate `−log u`, which `γ₀ⁿ` moves by `n ζ`. -/
def rap (q : Dom ζ) : ℝ := -Real.log q.U

theorem continuous_rap : Continuous (rap : Dom ζ → ℝ) := (continuous_U.log fun q => q.U_pos.ne').neg

theorem rap_smul (n : Multiplicative ℤ) (q : Dom ζ) : (n • q).rap = q.rap + n.toAdd * ζ := by
  rw [rap, U_smul, Real.log_mul (Real.exp_pos _).ne' q.U_pos.ne', Real.log_exp, rap]; ring

theorem ext_rap {p q : Dom ζ} (hX : p.X = q.X) (hY : p.Y = q.Y) (h : p.rap = q.rap) : p = q :=
  ext_coords hX hY (Real.log_injOn_pos p.U_pos q.U_pos (neg_injective h))

theorem eq_one_of_smul_eq (hζ : 0 < ζ) (n : Multiplicative ℤ) (q : Dom ζ) (h : n • q = q) : n = 1 := by
  have h1 := rap_smul n q
  rw [h] at h1
  have h2 : ((n.toAdd : ℤ) : ℝ) * ζ = 0 := by linarith
  have h3 := (mul_eq_zero.1 h2).resolve_right hζ.ne'
  exact toAdd_eq_zero.1 (by exact_mod_cast h3)

/-- The invariants of an orbit. -/
def inv (q : Dom ζ) : ℝ × ℝ × Circle := (q.X, q.Y, Circle.exp (2 * π * q.rap / ζ))

theorem continuous_inv : Continuous (inv : Dom ζ → _) :=
  continuous_X.prodMk (continuous_Y.prodMk (Circle.exp.continuous.comp ((continuous_const.mul continuous_rap).div_const ζ)))

theorem inv_smul (hζ : 0 < ζ) (n : Multiplicative ℤ) (q : Dom ζ) : (n • q).inv = q.inv := by
  unfold inv
  rw [X_smul, Y_smul, rap_smul]
  refine Prod.ext rfl (Prod.ext rfl (Circle.exp_eq_exp.2 ⟨n.toAdd, ?_⟩))
  field_simp

theorem exists_smul_eq (hζ : 0 < ζ) {p q : Dom ζ} (h : p.inv = q.inv) : ∃ n : Multiplicative ℤ, n • p = q := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg (fun z => z.2.2) h)
  refine ⟨Multiplicative.ofAdd (-m), ext_rap ((X_smul _ _).trans (congrArg (fun z => z.1) h))
    ((Y_smul _ _).trans (congrArg (fun z => z.2.1) h)) ?_⟩
  rw [rap_smul]
  change p.rap + ((-m : ℤ) : ℝ) * ζ = q.rap
  field_simp at hm
  push_cast
  linarith

theorem isProperlyDiscontinuous (hζ : 0 < ζ) : IsProperlyDiscontinuous (Multiplicative ℤ) (Dom ζ) := by
  refine ⟨fun q => ⟨{p | |p.rap - q.rap| < ζ / 2}, (isOpen_lt (continuous_rap.sub continuous_const).abs continuous_const).mem_nhds
    (by simp [hζ]), fun n hn => ?_⟩, fun p q hpq => ?_⟩
  · obtain ⟨_, ⟨z, hz, rfl⟩, hnz⟩ := hn
    simp only [mem_setOf_eq, rap_smul] at hz hnz
    have h1 : |((n.toAdd : ℤ) : ℝ) * ζ| < 1 * ζ := by
      have := abs_lt.1 hz
      have := abs_lt.1 hnz
      rw [abs_lt]; constructor <;> linarith
    rw [abs_mul, abs_of_pos hζ] at h1
    have h2 := lt_of_mul_lt_mul_right h1 hζ.le
    have h3 : |n.toAdd| < 1 := by exact_mod_cast h2
    rw [toAdd_eq_zero.1 (Int.abs_lt_one_iff.1 h3), one_smul]
  · have hne : p.inv ≠ q.inv := fun h => by
      obtain ⟨n, hn⟩ := exists_smul_eq hζ h
      exact hpq n hn
    obtain ⟨O, O', hO, hO', hp, hq, hd⟩ := t2_separation hne
    refine ⟨_, continuous_inv.continuousAt.preimage_mem_nhds (hO.mem_nhds hp), _,
      continuous_inv.continuousAt.preimage_mem_nhds (hO'.mem_nhds hq), fun n => ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hz'
    rw [mem_preimage, inv_smul hζ] at hz'
    exact Set.disjoint_left.1 hd hz hz'

/-- The structure of the quadric on `{t > y₂}`. -/
def structure_ (ζ : ℝ) : SingularKStructure (-1) (Dom ζ) := AcausalSlice.adsQuadricStructure.restrictOpens domOpens

theorem isQuotientAction (hζ : 0 < ζ) : (structure_ ζ).IsQuotientAction (Multiplicative ℤ) := by
  refine ⟨fun n => ⟨fun _ _ => Iff.rfl, ?_⟩, (isProperlyDiscontinuous hζ).exists_nhds, fun q _ n h => eq_one_of_smul_eq hζ n q h⟩
  rintro x - - _ ⟨e, he, h1, rfl⟩ - _ ⟨e', he', h2, rfl⟩ -
  obtain rfl := mem_singleton_iff.1 he
  obtain rfl := mem_singleton_iff.1 he'
  exact ⟨adsBTZGamma (n.toAdd * ζ), .of_forall fun y => rfl⟩

end Dom

/-- **The extension** `{t > y₂}/⟨γ₀⟩`. -/
abbrev Quo (ζ : ℝ) : Type := Orbits (Multiplicative ℤ) (Dom ζ)

namespace Quo

variable {ζ : ℝ}

/-- The projection. -/
abbrev proj : Dom ζ → Quo ζ := orbitMk (Multiplicative ℤ)

/-- The structure. -/
def str (hζ : 0 < ζ) : SingularKStructure (-1) (Quo ζ) := (Dom.structure_ ζ).quotient _ (Dom.isQuotientAction hζ)

@[simp] theorem str_sing (hζ : 0 < ζ) : (str hζ).sing = ∅ := by
  rw [str, quotient_sing]; exact image_empty _

theorem t2Space (hζ : 0 < ζ) : T2Space (Quo ζ) := (Dom.isProperlyDiscontinuous hζ).t2Space

theorem exists_isIso_proj (hζ : 0 < ζ) (q : Dom ζ) : ∃ ψ : OpenPartialHomeomorph (Dom ζ) (Quo ζ), q ∈ ψ.source ∧
    (ψ : Dom ζ → Quo ζ) = proj ∧ (Dom.structure_ ζ).IsIso (str hζ) ψ :=
  exists_isIso_quotient_of_free (Dom.isQuotientAction hζ) (Dom.eq_one_of_smul_eq hζ) q

/-- `x₀` on the quotient. -/
def X (z : Quo ζ) : ℝ := Quotient.lift Dom.X (fun _ _ h => by
  obtain ⟨n, hn⟩ := h; rw [← hn]; exact Dom.X_smul n _) z
/-- `y₁` on the quotient. -/
def Y (z : Quo ζ) : ℝ := Quotient.lift Dom.Y (fun _ _ h => by
  obtain ⟨n, hn⟩ := h; rw [← hn]; exact Dom.Y_smul n _) z

@[simp] theorem X_proj (q : Dom ζ) : X (proj q) = q.X := rfl
@[simp] theorem Y_proj (q : Dom ζ) : Y (proj q) = q.Y := rfl

theorem continuous_X : Continuous (X : Quo ζ → ℝ) := Dom.continuous_X.quotient_lift _
theorem continuous_Y : Continuous (Y : Quo ζ → ℝ) := Dom.continuous_Y.quotient_lift _

/-- `s = 1 + y₁² − x₀² = t² − y₂²`: positive on `E/⟨γ₀⟩`, zero on the horizon, negative beyond it. -/
def S (z : Quo ζ) : ℝ := 1 + Y z ^ 2 - X z ^ 2

theorem continuous_S : Continuous (S : Quo ζ → ℝ) := (continuous_const.add (continuous_Y.pow 2)).sub (continuous_X.pow 2)

theorem S_proj (q : Dom ζ) : S (proj q) = q.U * q.V := by
  have := q.quadric; rw [S, X_proj, Y_proj]; linarith

end Quo

/-! ## 3. The black hole `ℬ ∖ (c ∪ c₊)` in the extension -/

section Cover

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {K P N : Type*} [TopologicalSpace K] [TopologicalSpace P] [TopologicalSpace N]

/-- A map `f : P → N` is an isomorphism if it is one seen from a space `K` that covers `P` by local isomorphisms. -/
theorem isIso_of_cover {C : SingularChartStructure G X K} {A : SingularChartStructure G X P} {B : SingularChartStructure G X N}
    {pr : K → P} (hpr : Function.Surjective pr) (φ : OpenPartialHomeomorph P N)
    (h : ∀ w, ∃ ψ : OpenPartialHomeomorph K P, w ∈ ψ.source ∧ EqOn ψ pr ψ.source ∧ C.IsIso A ψ)
    (h' : ∀ w, ∃ χ : OpenPartialHomeomorph K N, w ∈ χ.source ∧ EqOn χ (fun v => φ (pr v)) χ.source ∧ C.IsIso B χ) : A.IsIso B φ := by
  refine isIso_of_eventually_eq fun x _ => ?_
  obtain ⟨w, rfl⟩ := hpr x
  obtain ⟨ψ, h1, h2, h3⟩ := h w
  obtain ⟨χ, k1, k2, k3⟩ := h' w
  exact exists_isIso_eventually_eq_of_comp h1 h2 h3 k1 k2 k3 fun _ => rfl

end Cover

section Black

variable {ζ : ℝ} (hζ : 0 < ζ)

/-- `E → {t > y₂}`, the covering map of the quadric. -/
def inE (w : AdSBTZDomain ζ) : Dom ζ := ⟨adsCover w.pt, by
  have h : adsCover w.pt ∈ adsCover '' adsGeodDomain := mem_image_of_mem _ w.pt_mem
  rw [image_adsCover_adsGeodDomain] at h
  exact (abs_lt.1 (show |((adsCover w.pt : kModel (-1) 2) : KAmb 2).2.2 1| < _ from h)).2⟩

theorem inE_smul (n : Multiplicative ℤ) (w : AdSBTZDomain ζ) : inE (n • w) = n • inE w :=
  Dom.ext (by rw [Dom.pt_smul, ← adsBTZGamma_zpow]; exact adsCover_pt_smul n w)

theorem inE_injective : Function.Injective (inE (ζ := ζ)) := fun v w h =>
  AdSBTZDomain.ext (injOn_adsCover_adsGeodDomain v.pt_mem w.pt_mem (congrArg Dom.pt h))

theorem isOpenEmbedding_inE : IsOpenEmbedding (inE (ζ := ζ)) := by
  refine .of_continuous_injective_isOpenMap ((continuous_adsCover.comp AdSBTZDomain.continuous_pt).subtype_mk _) inE_injective fun O hO => ?_
  have h1 : IsOpen (AdSBTZDomain.pt '' O) := isOpen_adsGeodDomain.isOpenMap_subtype_val O hO
  have h2 := (isCoveringMap_adsCover (d := 2)).isLocalHomeomorph.isOpenMap _ h1
  convert h2.preimage (Dom.continuous_pt (ζ := ζ)) using 1
  ext q
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, h⟩; exact ⟨w, hw, Dom.ext h⟩

/-- The image of `E` is `{v > 0}`. -/
theorem mem_range_inE {q : Dom ζ} (h : 0 < q.V) : ∃ w, inE w = q := by
  have h1 : q.pt ∈ adsCover '' adsGeodDomain := by
    rw [image_adsCover_adsGeodDomain]
    have := q.U_pos
    simp only [Dom.U, Dom.V] at this h
    show |(q.pt : KAmb 2).2.2 1| < (q.pt : KAmb 2).2.1
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  obtain ⟨w, hw, e⟩ := h1
  exact ⟨AdSBTZDomain.mk w hw, Dom.ext e⟩

theorem V_inE_pos (w : AdSBTZDomain ζ) : 0 < (inE w).V := by
  have h : adsCover w.pt ∈ adsCover '' adsGeodDomain := mem_image_of_mem _ w.pt_mem
  rw [image_adsCover_adsGeodDomain] at h
  have h' := (abs_lt.1 (show |((adsCover w.pt : kModel (-1) 2) : KAmb 2).2.2 1| < _ from h)).1
  have h2 : 0 < ((adsCover w.pt : kModel (-1) 2) : KAmb 2).2.1 + ((adsCover w.pt : kModel (-1) 2) : KAmb 2).2.2 1 := by linarith
  exact h2

instance : Nonempty (AdSBTZDomain ζ) := ⟨adsBTZBase ζ⟩

theorem isIso_inE : (adsBTZStructure ζ).IsIso (Dom.structure_ ζ) ((isOpenEmbedding_inE (ζ := ζ)).toOpenPartialHomeomorph _) := by
  refine ⟨fun x _ => Iff.rfl, fun x _ _ e he hxe e' he' _ => ?_⟩
  obtain ⟨f, hf, h, rfl⟩ := he
  obtain ⟨f', hf', h', rfl⟩ := he'
  obtain rfl := mem_singleton_iff.1 hf'
  rw [OpenPartialHomeomorph.subtypeRestr_source] at hxe
  change x.pt ∈ f.source at hxe
  have hf1 : f ∈ gxPullbackAtlas (kGroup (-1) 2) (kModel (-1) 2) (adsCover (d := 2)) := by
    rw [← maximalAtlas_adsCover]; exact hf
  obtain ⟨g, hg⟩ := hf1 x.pt hxe
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq] at hg
  exact ⟨g, AdSBTZDomain.continuous_pt.continuousAt.eventually hg⟩

/-- `E/⟨γ₀⟩ → {t > y₂}/⟨γ₀⟩`. -/
def quoE (z : Orbits (Multiplicative ℤ) (AdSBTZDomain ζ)) : Quo ζ :=
  Quotient.lift (fun w => Quo.proj (inE w)) (fun _ v h => by
    obtain ⟨n, hn⟩ := h
    change n • v = _ at hn
    rw [← hn, inE_smul]; exact orbitMk_smul n _) z

@[simp] theorem quoE_mk (w : AdSBTZDomain ζ) : quoE (orbitMk (Multiplicative ℤ) w) = Quo.proj (inE w) := rfl

theorem isOpenEmbedding_quoE : IsOpenEmbedding (quoE (ζ := ζ)) := by
  have hc : Continuous fun w : AdSBTZDomain ζ => (Quo.proj (inE w)) := continuous_quot_mk.comp isOpenEmbedding_inE.continuous
  have ho : IsOpenMap (Quo.proj (ζ := ζ)) := isOpenMap_quotient_mk'_mul
  refine .of_continuous_injective_isOpenMap (hc.quotient_lift _) (fun a b h => ?_) fun O hO => ?_
  · induction a using Quotient.inductionOn with | h v => ?_
    induction b using Quotient.inductionOn with | h w => ?_
    obtain ⟨n, hn⟩ := exists_smul_eq_of_orbitMk_eq (h : Quo.proj (inE v) = Quo.proj (inE w))
    rw [← inE_smul] at hn
    have := inE_injective hn
    rw [← this]; exact (orbitMk_smul n v).symm
  · have h1 := ho _ (isOpenEmbedding_inE.isOpenMap _ (hO.preimage (continuous_quot_mk : Continuous (orbitMk (Multiplicative ℤ) : AdSBTZDomain ζ → _))))
    convert h1 using 1
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      induction a using Quotient.inductionOn with | h v => exact ⟨_, ⟨v, ha, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨_, hv, rfl⟩

/-- `E/⟨γ₀⟩ → ℬ`. -/
def inB (z : Orbits (Multiplicative ℤ) (AdSBTZDomain ζ)) : AdSBTZSpace 0 ζ :=
  ((adsBTZSpaceOrbitsHomeo 0 (half_pos hζ) (by linarith : 2 * (ζ / 2) ≤ ζ)).symm z).1

theorem inB_mk (w : AdSBTZDomain ζ) : inB hζ (orbitMk (Multiplicative ℤ) w) = adsBTZClass 0 hζ w.pt := by
  rw [adsBTZClass_eq_gluedIncl 0 (half_pos hζ) (by linarith : 2 * (ζ / 2) ≤ ζ) hζ w, adsBTZSpaceGluedIncl_apply]; rfl

theorem isOpenEmbedding_inB : IsOpenEmbedding (inB hζ) := by
  have h := AdSBTZSpace.isClosed_lines (0 : ℝ) hζ
  exact ((h.1.union h.2).isOpen_compl.isOpenEmbedding_subtypeVal).comp (Homeomorph.isOpenEmbedding _)

theorem range_inB : range (inB hζ) = (AdSBTZSpace.pastLine 0 ζ ∪ AdSBTZSpace.futureLine 0 ζ)ᶜ := by
  ext z
  constructor
  · rintro ⟨a, rfl⟩; exact Subtype.prop _
  · intro hz; exact ⟨adsBTZSpaceOrbitsHomeo 0 (half_pos hζ) (by linarith : 2 * (ζ / 2) ≤ ζ) ⟨z, hz⟩, by rw [inB, Homeomorph.symm_apply_apply]⟩

instance : Nonempty (Orbits (Multiplicative ℤ) (AdSBTZDomain ζ)) := ⟨orbitMk _ (adsBTZBase ζ)⟩

/-- **The black hole `ℬ ∖ (c ∪ c₊)` in the extension**, an open partial homeomorphism `ℬ → {t > y₂}/⟨γ₀⟩`. -/
def inQuo : OpenPartialHomeomorph (AdSBTZSpace 0 ζ) (Quo ζ) :=
  ((isOpenEmbedding_inB hζ).toOpenPartialHomeomorph _).symm.trans (isOpenEmbedding_quoE.toOpenPartialHomeomorph _)

theorem inQuo_source : (inQuo hζ).source = (AdSBTZSpace.pastLine 0 ζ ∪ AdSBTZSpace.futureLine 0 ζ)ᶜ := by
  rw [inQuo, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target,
    IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ, range_inB]

theorem inQuo_inB (z : Orbits (Multiplicative ℤ) (AdSBTZDomain ζ)) : inQuo hζ (inB hζ z) = quoE z := by
  rw [inQuo, OpenPartialHomeomorph.coe_trans, Function.comp_apply, (isOpenEmbedding_inB hζ).toOpenPartialHomeomorph_left_inv]; rfl

theorem isIso_inQuo : (adsBTZSpaceStructure 0 hζ).IsIso (Quo.str hζ) (inQuo hζ) := by
  have h1 : (adsBTZ hζ.ne').IsIso (adsBTZSpaceStructure 0 hζ) ((isOpenEmbedding_inB hζ).toOpenPartialHomeomorph _) := by
    refine isIso_of_cover (C := adsBTZStructure ζ) (pr := orbitMk (Multiplicative ℤ)) Quotient.mk_surjective _ (fun w => ?_) fun w => ?_
    · obtain ⟨ψ, a, b, c⟩ := exists_isIso_adsBTZ hζ.ne' w
      exact ⟨ψ, a, fun v _ => congrFun b v, c⟩
    · obtain ⟨ψ, a, b, c⟩ := exists_isIso_adsBTZClassOf 0 (half_pos hζ) (by linarith : 2 * (ζ / 2) ≤ ζ) hζ w
      exact ⟨ψ, a, fun v _ => (b v).trans (inB_mk hζ v).symm, c⟩
  have h2 : (adsBTZ hζ.ne').IsIso (Quo.str hζ) (isOpenEmbedding_quoE.toOpenPartialHomeomorph _) := by
    refine isIso_of_cover (C := adsBTZStructure ζ) (pr := orbitMk (Multiplicative ℤ)) Quotient.mk_surjective _ (fun w => ?_) fun w => ?_
    · obtain ⟨ψ, a, b, c⟩ := exists_isIso_adsBTZ hζ.ne' w
      exact ⟨ψ, a, fun v _ => congrFun b v, c⟩
    · obtain ⟨χ, a, b, c⟩ := Quo.exists_isIso_proj hζ (inE w)
      refine ⟨((isOpenEmbedding_inE (ζ := ζ)).toOpenPartialHomeomorph _).trans χ, ?_, fun v _ => ?_, isIso_inE.trans c⟩
      · rw [OpenPartialHomeomorph.trans_source]; exact ⟨trivial, a⟩
      · exact congrFun b (inE v)
  exact h1.symm.trans h2

/-- A point of `ℬ` off the lines is the class of a point of `E`. -/
theorem exists_class {z : AdSBTZSpace 0 ζ} (hz : z ∈ (inQuo hζ).source) : ∃ w : AdSBTZDomain ζ, z = adsBTZClass 0 hζ w.pt ∧ inQuo hζ z = Quo.proj (inE w) := by
  rw [inQuo_source, ← range_inB hζ] at hz
  obtain ⟨a, rfl⟩ := hz
  induction a using Quotient.inductionOn with | h w => exact ⟨w, inB_mk hζ w, inQuo_inB hζ _⟩

theorem X_inQuo {z : AdSBTZSpace 0 ζ} (hz : z ∈ (inQuo hζ).source) : (inQuo hζ z).X = AdSBTZSpace.x₀ 0 ζ z ∧ (inQuo hζ z).Y = AdSBTZSpace.y₁ 0 ζ z ∧
    0 < (inQuo hζ z).S := by
  obtain ⟨w, h1, h2⟩ := exists_class hζ hz
  obtain ⟨h3, h4⟩ := x₀_y₁_adsBTZClass 0 hζ (w := w.pt) (Or.inl w.pt_mem)
  rw [h2, h1, h3, h4, Quo.S_proj]
  exact ⟨rfl, rfl, mul_pos (Dom.U_pos _) (V_inE_pos w)⟩

/-- The image of the black hole is `{s > 0}`. -/
theorem mem_target_inQuo {z : Quo ζ} (hz : 0 < z.S) : z ∈ (inQuo hζ).target := by
  induction z using Quotient.inductionOn with | h q => ?_
  have h : 0 < (Quo.proj q).S := hz
  rw [Quo.S_proj] at h
  obtain ⟨w, rfl⟩ := mem_range_inE (pos_of_mul_pos_right h q.U_pos.le)
  have h1 : inB hζ (orbitMk (Multiplicative ℤ) w) ∈ (inQuo hζ).source := by
    rw [inQuo_source, ← range_inB]; exact mem_range_self _
  have h2 := (inQuo hζ).map_source h1
  rwa [inQuo_inB] at h2

end Black

/-! ## 4. The neighbourhoods of a point of `c₊` -/

section Near

variable {ζ : ℝ} (hζ : 0 < ζ)

/-- The point of abscissa `b` of the line `c₊` of `ℬ`. -/
def linePt (b : ℝ) : AdSBTZSpace 0 ζ := AdSBTZSpace.mk 0 ζ ⟨AdSCover.mk π (b • eSp 0), adsConjPt_mem_closure_adsBTZW 0 hζ b⟩

theorem linePt_mem (b : ℝ) : linePt hζ b ∈ AdSBTZSpace.futureLine 0 ζ := by
  refine (?_ : linePt hζ b ∈ adsBTZLine 0 ζ (-1)) |> fun h => by rwa [adsBTZLine, if_neg (by norm_num)] at h
  rw [mem_adsBTZLine_iff 0 hζ (Or.inr rfl)]
  exact ⟨b, congrArg _ (Subtype.ext (show AdSCover.mk π (b • eSp 0) = AdSCover.mk (Real.arccos (-1)) (b • eSp 0) by rw [Real.arccos_neg_one]))⟩

theorem x₀_linePt (b : ℝ) : AdSBTZSpace.x₀ 0 ζ (linePt hζ b) = -√(1 + b ^ 2) ∧ AdSBTZSpace.y₁ 0 ζ (linePt hζ b) = b := by
  have h := adsBTZEdge_coords b (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)
  rw [Real.arccos_neg_one] at h
  rw [linePt, AdSBTZSpace.x₀_mk, AdSBTZSpace.y₁_mk]
  exact ⟨by rw [h.1]; ring, h.2.2.1⟩

/-- `x₀` and `y₁` through the homeomorphism `ℬ ≃ₜ 𝕊² × ℝ`. -/
theorem homeo_coords (z : AdSBTZSpace 0 ζ) : ((adsBTZSpaceHomeo 0 hζ z).1 : Euc3).fst = -AdSBTZSpace.x₀ 0 ζ z / √(1 + AdSBTZSpace.y₁ 0 ζ z ^ 2) ∧
    (adsBTZSpaceHomeo 0 hζ z).2 = AdSBTZSpace.y₁ 0 ζ z := by
  obtain ⟨p, rfl⟩ := AdSBTZSpace.mk_surjective 0 ζ z
  rw [adsBTZSpaceHomeo_mk, AdSBTZSpace.x₀_mk, AdSBTZSpace.y₁_mk]
  exact ⟨rfl, rfl⟩

/-- **A neighbourhood of a point of `c₊` contains a piece `{x₀ < 0, |y₁ − b| < δ, |1 + y₁² − x₀²| < δ}` of `ℬ`.** -/
theorem exists_box (b : ℝ) {N : Set (AdSBTZSpace 0 ζ)} (hN : N ∈ 𝓝 (linePt hζ b)) : ∃ δ > 0, ∀ z : AdSBTZSpace 0 ζ,
    AdSBTZSpace.x₀ 0 ζ z < 0 → |AdSBTZSpace.y₁ 0 ζ z - b| < δ → |1 + AdSBTZSpace.y₁ 0 ζ z ^ 2 - AdSBTZSpace.x₀ 0 ζ z ^ 2| < δ → z ∈ N := by
  set Ψ := adsBTZSpaceHomeo 0 hζ
  let g : Sph2 × ℝ → ℝ × ℝ := Prod.map (fun s => (s : Euc3).fst) id
  have hfst : Continuous fun s : Sph2 => (s : Euc3).fst :=
    continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 ℝ ℂ).comp continuous_subtype_val)
  have hg : IsClosedMap g := (hfst.isProperMap.prodMap isProperMap_id).isClosedMap
  have hbN : Ψ.symm ⁻¹' N ∈ 𝓝 ((northPole, b) : Sph2 × ℝ) := by
    refine Ψ.symm.continuous.continuousAt.preimage_mem_nhds ?_
    rw [← adsBTZSpaceHomeo_future 0 hζ b, Homeomorph.symm_apply_apply]; exact hN
  have h1 : ∀ᶠ y in 𝓝 ((1, b) : ℝ × ℝ), ∀ x ∈ g ⁻¹' {y}, x ∈ Ψ.symm ⁻¹' N := by
    refine hg.eventually_nhds_fiber _ fun x hx => ?_
    obtain ⟨s, y⟩ := x
    obtain ⟨h, c, rfl⟩ := exists_adsBTZSpherePt s
    have h2 : (h : ℝ) = 1 := congrArg Prod.fst hx
    have h3 : y = b := congrArg Prod.snd hx
    rw [adsBTZSpherePt_north h c h2, h3]; exact hbN
  have hc : ContinuousAt (fun q : ℝ × ℝ => ((√(1 + q.2 ^ 2 - q.1) / √(1 + q.2 ^ 2), q.2) : ℝ × ℝ)) (0, b) := by
    refine ContinuousAt.prodMk (ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)) (by fun_prop)
  have h0 : ((√(1 + b ^ 2 - 0) / √(1 + b ^ 2), b) : ℝ × ℝ) = (1, b) := by
    rw [sub_zero, div_self (by positivity)]
  have h2 := hc.eventually (by simpa only [h0] using h1)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨δ, hδ, fun z hz0 hz1 hz2 => ?_⟩
  have h3 := @hb (1 + AdSBTZSpace.y₁ 0 ζ z ^ 2 - AdSBTZSpace.x₀ 0 ζ z ^ 2, AdSBTZSpace.y₁ 0 ζ z) (by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]; exact ⟨hz2, hz1⟩) (Ψ z) (by
      obtain ⟨e1, e2⟩ := homeo_coords hζ z
      refine Prod.ext ?_ e2
      show ((Ψ z).1 : Euc3).fst = _
      rw [e1]
      simp only
      rw [show 1 + AdSBTZSpace.y₁ 0 ζ z ^ 2 - (1 + AdSBTZSpace.y₁ 0 ζ z ^ 2 - AdSBTZSpace.x₀ 0 ζ z ^ 2) = (-AdSBTZSpace.x₀ 0 ζ z) ^ 2 by ring,
        Real.sqrt_sq (by linarith)])
  rwa [mem_preimage, Homeomorph.symm_apply_apply] at h3

end Near

/-! ## 5. The gluing -/

section Tool

variable {κ : ℝ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {A : SingularKStructure κ M} {B : SingularKStructure κ N}

/-- An isomorphism between open sets, read between smaller ones, is an isometric embedding. -/
theorem isIsometricEmbedding_restrict {χ : OpenPartialHomeomorph M N} (h : A.IsIso B χ) {O : Opens M} (hne : Nonempty O) {W : Opens N}
    (hO : ∀ m ∈ O, m ∈ χ.source) (hW : ∀ m ∈ O, χ m ∈ W) :
    (A.restrictOpens O).IsIsometricEmbedding (B.restrictOpens W) fun o => ⟨χ o.1, hW o.1 o.2⟩ := by
  have h1 : (A.restrictOpens O).IsIsometricEmbedding B (fun o => χ o.1) := by
    refine ⟨(O.openPartialHomeomorphSubtypeCoe hne).trans χ, ?_, rfl, (A.isIso_restrictOpens_incl O hne).trans h⟩
    rw [OpenPartialHomeomorph.trans_source, O.openPartialHomeomorphSubtypeCoe_source, univ_inter]
    exact eq_univ_of_forall fun o => hO o.1 o.2
  exact h1.codRestrict W fun o => hW o.1 o.2

end Tool

/-- The piece `{x₀ < 0, |y₁| < ρ, s < ρ}` of the extension, `s = t² − y₂²`. -/
def box (ζ ρ : ℝ) : Opens (Quo ζ) := ⟨{z | z.X < 0 ∧ |z.Y| < ρ ∧ z.S < ρ},
  (isOpen_lt Quo.continuous_X continuous_const).inter ((isOpen_lt Quo.continuous_Y.abs continuous_const).inter
    (isOpen_lt Quo.continuous_S continuous_const))⟩

/-- **What is glued.** `A` a singular AdS structure on `M`, `F ⊂ M` closed; `ψ` an isomorphism of an open set of `M` with an open set of `ℬ`; near `c₊(0)`, `F` is, through `ψ`, the singular set. -/
structure Datum {M : Type*} [TopologicalSpace M] (A : SingularKStructure (-1) M) (F : Set M) where
  /-- the period -/
  ζ : ℝ
  ζ_pos : 0 < ζ
  closed : IsClosed F
  /-- the chart of `M` near a point of a future BTZ-like line -/
  ψ : OpenPartialHomeomorph M (AdSBTZSpace 0 ζ)
  isIso : A.IsIso (adsBTZSpaceStructure 0 ζ_pos) ψ
  /-- the size of the piece glued -/
  ρ : ℝ
  ρ_pos : 0 < ρ
  ρ_le : ρ ≤ 1
  good : ∀ z : AdSBTZSpace 0 ζ, AdSBTZSpace.x₀ 0 ζ z < 0 → |AdSBTZSpace.y₁ 0 ζ z| < ρ →
    |1 + AdSBTZSpace.y₁ 0 ζ z ^ 2 - AdSBTZSpace.x₀ 0 ζ z ^ 2| < ρ → z ∈ ψ.target ∧ (ψ.symm z ∈ F ↔ ψ.symm z ∈ A.sing)

/-- **Such data exist** at every point of a future BTZ-like line near which `F` is the singular set. -/
theorem exists_datum {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {F : Set M} (hF : IsClosed F) {x : M}
    {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData} (h : A.IsSingLinePointVia x Δ) (hC : C.HasType .btzFuture)
    (hx : ∀ᶠ m in 𝓝 x, m ∈ F ↔ m ∈ A.sing) : Nonempty (Datum A F) := by
  obtain ⟨C', Δ', ζ, hζ, hl, φ, hφx, hO, hφ⟩ := exists_isBTZLine_of_btzFuture h hC
  set ψ := φ.trans (hl.lineChart 0 hζ)
  have hψ : A.IsIso (adsBTZSpaceStructure 0 hζ) ψ := hφ.trans (hl.isIso_lineChart 0 hζ (half_pos hζ) (by linarith : 2 * (ζ / 2) ≤ ζ))
  have hxs : x ∈ ψ.source := by
    rw [OpenPartialHomeomorph.trans_source, hl.lineChart_source 0 hζ]; exact ⟨hφx, trivial⟩
  have hψx : ψ x = linePt hζ 0 := by
    change hl.lineChart 0 hζ (φ x) = _
    rw [hl.lineChart_apply, (hl.lineHomeo_vertex 0 hζ hO).1]
    exact congrArg _ (Subtype.ext (show AdSCover.mk (Real.arccos (-1)) ((0 : ℝ) • eSp 0) = AdSCover.mk π ((0 : ℝ) • eSp 0) by rw [Real.arccos_neg_one]))
  have hN : {z | z ∈ ψ.target ∧ (ψ.symm z ∈ F ↔ ψ.symm z ∈ A.sing)} ∈ 𝓝 (linePt hζ 0) := by
    rw [← hψx]
    refine inter_mem (ψ.open_target.mem_nhds (ψ.map_source hxs)) ?_
    have h1 : Tendsto ψ.symm (𝓝 (ψ x)) (𝓝 x) := by
      have := ψ.continuousAt_symm (ψ.map_source hxs)
      unfold ContinuousAt at this
      rwa [ψ.left_inv hxs] at this
    exact h1.eventually hx
  obtain ⟨ρ, hρ, hb⟩ := exists_box hζ 0 hN
  exact ⟨⟨ζ, hζ, hF, ψ, hψ, min ρ 1, lt_min hρ one_pos, min_le_right _ _, fun z h1 h2 h3 =>
    hb z h1 (by rw [sub_zero]; exact h2.trans_le (min_le_left _ _)) (h3.trans_le (min_le_left _ _))⟩⟩

namespace Datum

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {F : Set M} (D : Datum A F)

/-- `M ∖ F`. -/
def left : Opens M := ⟨Fᶜ, D.closed.isOpen_compl⟩

/-- The part of `M` that is glued: the points off the line `c₊` that `ψ` sends in `{x₀ < 0, |y₁| < ρ, s < ρ}`. -/
def mid : Opens M := ⟨(D.ψ.trans (inQuo D.ζ_pos)).source ∩ (D.ψ.trans (inQuo D.ζ_pos)) ⁻¹' (box D.ζ D.ρ),
  (D.ψ.trans (inQuo D.ζ_pos)).isOpen_inter_preimage (box D.ζ D.ρ).2⟩

/-- `ψ`, continued in the extension. -/
def χ : OpenPartialHomeomorph M (Quo D.ζ) := D.ψ.trans (inQuo D.ζ_pos)

theorem isIso_χ : A.IsIso (Quo.str D.ζ_pos) D.χ := D.isIso.trans (isIso_inQuo D.ζ_pos)

theorem mid_mem {m : M} (h : m ∈ D.mid) : m ∈ D.ψ.source ∧ D.ψ m ∈ (inQuo D.ζ_pos).source ∧ m ∈ D.χ.source ∧ D.χ m ∈ box D.ζ D.ρ := by
  have h1 : m ∈ (D.ψ.trans (inQuo D.ζ_pos)).source := h.1
  refine ⟨?_, ?_, h1, h.2⟩ <;> rw [OpenPartialHomeomorph.trans_source] at h1
  exacts [h1.1, h1.2]

/-- The coordinates of a glued point. -/
theorem mid_coords {m : M} (h : m ∈ D.mid) : (D.χ m).X = AdSBTZSpace.x₀ 0 D.ζ (D.ψ m) ∧ (D.χ m).Y = AdSBTZSpace.y₁ 0 D.ζ (D.ψ m) ∧
    0 < (D.χ m).S ∧ (D.χ m).S = 1 + AdSBTZSpace.y₁ 0 D.ζ (D.ψ m) ^ 2 - AdSBTZSpace.x₀ 0 D.ζ (D.ψ m) ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := X_inQuo D.ζ_pos (D.mid_mem h).2.1
  change (D.χ m).X = _ at h1
  change (D.χ m).Y = _ at h2
  exact ⟨h1, h2, h3, by rw [Quo.S, h1, h2]⟩

theorem sing_ℬ : (adsBTZSpaceStructure 0 D.ζ_pos).sing = AdSBTZSpace.pastLine 0 D.ζ ∪ AdSBTZSpace.futureLine 0 D.ζ :=
  adsBTZSpaceStructureOf_sing _ _ _

/-- The glued points are regular, and outside `F`. -/
theorem mid_le_left : D.mid ≤ D.left := by
  intro m hm
  obtain ⟨h1, h2, -, h4⟩ := D.mid_mem hm
  obtain ⟨e1, e2, e3, e4⟩ := D.mid_coords hm
  obtain ⟨b1, b2, b3⟩ := h4
  have hreg : m ∉ A.sing := fun h => by
    have := (D.isIso.1 m h1).2 h
    rw [D.sing_ℬ] at this
    rw [inQuo_source] at h2
    exact h2 this
  have h5 := (D.good (D.ψ m) (e1 ▸ b1) (e2 ▸ b2) (by rw [← e4, abs_of_pos e3]; exact b3)).2
  rw [D.ψ.left_inv h1] at h5
  exact fun h => hreg (h5.1 h)

/-- Every point of the piece with `s > 0` is glued. -/
theorem exists_mid {z : Quo D.ζ} (hz : z ∈ box D.ζ D.ρ) (hs : 0 < z.S) : ∃ m ∈ D.mid, D.χ m = z := by
  have h1 := mem_target_inQuo D.ζ_pos hs
  set w := (inQuo D.ζ_pos).symm z
  have hw : w ∈ (inQuo D.ζ_pos).source := (inQuo D.ζ_pos).map_target h1
  have hwz : inQuo D.ζ_pos w = z := (inQuo D.ζ_pos).right_inv h1
  obtain ⟨e1, e2, e3⟩ := X_inQuo D.ζ_pos hw
  rw [hwz] at e1 e2 e3
  obtain ⟨b1, b2, b3⟩ := hz
  have h2 := (D.good w (e1 ▸ b1) (e2 ▸ b2) (by rw [← e1, ← e2]; change |z.S| < _; rw [abs_of_pos hs]; exact b3)).1
  have h3 : D.ψ (D.ψ.symm w) = w := D.ψ.right_inv h2
  have h4 : D.χ (D.ψ.symm w) = z := by
    change inQuo D.ζ_pos (D.ψ (D.ψ.symm w)) = z; rw [h3, hwz]
  refine ⟨D.ψ.symm w, ⟨?_, ?_⟩, h4⟩
  · rw [OpenPartialHomeomorph.trans_source]; exact ⟨D.ψ.map_target h2, by rw [mem_preimage, h3]; exact hw⟩
  · change D.χ (D.ψ.symm w) ∈ box D.ζ D.ρ; rw [h4]; exact (show z ∈ box D.ζ D.ρ from ⟨b1, b2, b3⟩)

/-- The inclusion of the glued part in the extension. -/
def j (o : D.mid) : box D.ζ D.ρ := ⟨D.χ o.1, (D.mid_mem o.2).2.2.2⟩

/-- **The extended spacetime**: `M ∖ F` and the piece of `{t > y₂}/⟨γ₀⟩`, glued along the part of the black hole near the line that they share. -/
abbrev Space : Type _ := Causal.Gluing (opensIncl D.mid_le_left) D.j

end Datum

/-! ## 6. Points and curves of the extension -/

namespace Dom

variable {ζ : ℝ}

/-- The point `x₀ = −√(1 + y² − s)`, `y₁ = y`, `t − y₂ = eˡ`, `t + y₂ = s e⁻ˡ`, for `s ≤ 1 + y²`. -/
def of (y l s : ℝ) (h : s ≤ 1 + y ^ 2) : Dom ζ :=
  ⟨⟨(-√(1 + y ^ 2 - s), ((Real.exp l + s * Real.exp (-l)) / 2, y • eSp 0 + ((s * Real.exp (-l) - Real.exp l) / 2) • eSp 1)), by
    have e : Real.exp l * Real.exp (-l) = 1 := by rw [← Real.exp_add]; simp
    rw [mem_kModel_neg_one_two_iff, adsRad_sq_two, neg_sq, Real.sq_sqrt (by linarith)]
    simp only [eSp, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    norm_num
    linear_combination s * e⟩, by
    show (_ : EuclideanSpace ℝ (Fin 2)) 1 < _
    simp only [eSp, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    norm_num
    linarith [Real.exp_pos l]⟩

variable {y l s : ℝ} (h : s ≤ 1 + y ^ 2)

@[simp] theorem X_of : (of y l s h : Dom ζ).X = -√(1 + y ^ 2 - s) := rfl
@[simp] theorem Y_of : (of y l s h : Dom ζ).Y = y := by
  show (y • eSp 0 + ((s * Real.exp (-l) - Real.exp l) / 2) • eSp 1 : EuclideanSpace ℝ (Fin 2)) 0 = y
  simp [eSp]
theorem t_of : ((of y l s h : Dom ζ).pt : KAmb 2).2.1 = (Real.exp l + s * Real.exp (-l)) / 2 := rfl
theorem y₂_of : ((of y l s h : Dom ζ).pt : KAmb 2).2.2 1 = (s * Real.exp (-l) - Real.exp l) / 2 := by
  show (y • eSp 0 + ((s * Real.exp (-l) - Real.exp l) / 2) • eSp 1 : EuclideanSpace ℝ (Fin 2)) 1 = _
  simp [eSp]
@[simp] theorem U_of : (of y l s h : Dom ζ).U = Real.exp l := by rw [U, t_of, y₂_of]; ring
@[simp] theorem V_of : (of y l s h : Dom ζ).V = s * Real.exp (-l) := by rw [V, t_of, y₂_of]; ring

theorem S_proj_of : (Quo.proj (of y l s h : Dom ζ)).S = s := by
  rw [Quo.S_proj, U_of, V_of]
  have e : Real.exp l * Real.exp (-l) = 1 := by rw [← Real.exp_add]; simp
  linear_combination s * e

/-- Every point with `x₀ ≤ 0` is of this form. -/
theorem eq_of (q : Dom ζ) (hX : q.X ≤ 0) : ∃ h : q.U * q.V ≤ 1 + q.Y ^ 2, q = of q.Y (Real.log q.U) (q.U * q.V) h := by
  have h1 := q.quadric
  refine ⟨by nlinarith [sq_nonneg q.X], ext_coords ?_ ?_ ?_⟩
  · rw [X_of, show 1 + q.Y ^ 2 - q.U * q.V = (-q.X) ^ 2 by linarith, Real.sqrt_sq (by linarith)]; ring
  · rw [Y_of]
  · rw [U_of, Real.exp_log q.U_pos]

theorem continuous_of {α : Type*} [TopologicalSpace α] {y l s : α → ℝ} (hy : Continuous y) (hl : Continuous l) (hs : Continuous s)
    (h : ∀ a, s a ≤ 1 + y a ^ 2) : Continuous fun a => (of (y a) (l a) (s a) (h a) : Dom ζ) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  fun_prop

/-- `KLt` between two points. -/
theorem klt_iff (p q : Dom ζ) : KLt (-1) (p.pt : KAmb 2) (q.pt : KAmb 2) ↔
    -1 < p.X * q.X - p.Y * q.Y + (p.U * q.V + p.V * q.U) / 2 ∧ p.X * q.X - p.Y * q.Y + (p.U * q.V + p.V * q.U) / 2 < 1 ∧
      0 < p.X * (q.U + q.V) - q.X * (p.U + p.V) := by
  rw [klt_neg_one_iff p.pt.2 q.pt.2]
  have h1 : kPolar (-1) (p.pt : KAmb 2) (q.pt : KAmb 2) = p.X * q.X - p.Y * q.Y + (p.U * q.V + p.V * q.U) / 2 := by
    rw [kPolar, minkB_two]; simp only [X, Y, U, V]; ring
  have h2 : p.X * (q.U + q.V) - q.X * (p.U + p.V) = 2 * adsTime (p.pt : KAmb 2) (q.pt : KAmb 2) := by
    rw [adsTime]; simp only [X, U, V]; ring
  rw [h1, h2]
  constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a, b, by linarith⟩

/-- A curve of `{t > y₂}` that is locally increasing for `KLt` goes to a time-like curve of the quotient. -/
theorem isCurve_proj (hζ : 0 < ζ) {c : ℝ → Dom ζ} (hc : Continuous c)
    (hloc : ∀ s ∈ Icc (0 : ℝ) 1, ∃ ε > 0, ∀ s₁ ∈ parWin s ε, ∀ s₂ ∈ parWin s ε, s₁ < s₂ → KLt (-1) ((c s₁).pt : KAmb 2) ((c s₂).pt : KAmb 2)) :
    (Quo.str hζ).IsCurve (KLt (-1)) (Quo.proj ∘ c) := by
  have hcp : Continuous (Quo.proj ∘ c) := continuous_quot_mk.comp hc
  refine ⟨hcp.continuousOn, fun s hs _ => ?_, fun s _ hl => absurd hl.1 (by simp)⟩
  obtain ⟨ψ, h1, h2, h3⟩ := Quo.exists_isIso_proj hζ (c s)
  have h4 : (Dom.structure_ ζ).RegClause (KLt (-1)) c s := by
    obtain ⟨ε, hε, h⟩ := hloc s hs
    exact ⟨_, ⟨_, rfl, ⟨(c s : domOpens)⟩, rfl⟩, ε, hε, fun s₁ hs₁ => ⟨by
      rw [OpenPartialHomeomorph.subtypeRestr_source]; trivial, fun s₂ hs₂ h12 => h s₁ hs₁ s₂ hs₂ h12⟩⟩
  have := h3.regClause (isKInvariant_klt (-1)) hc.continuousOn hs h1 (notMem_empty _) h4
  rwa [h2] at this

/-- **The closed time-like curve**: `s ↦ (−√2; −sinh (ζ s), 0, −cosh (ζ s))`, an orbit of the one-parameter group of `γ₀` beyond the horizon. -/
def loop (s : ℝ) : Dom ζ := of 0 (-(ζ * s)) (-1) (by norm_num)

theorem continuous_loop : Continuous (loop : ℝ → Dom ζ) :=
  continuous_of continuous_const (by fun_prop) continuous_const _

theorem smul_loop (s : ℝ) : Multiplicative.ofAdd (1 : ℤ) • (loop s : Dom ζ) = loop (s + 1) := by
  refine ext_coords ((X_smul _ _).trans rfl) ((Y_smul _ _).trans ?_) ((U_smul _ _).trans ?_)
  · rw [loop, loop, Y_of, Y_of]
  · rw [loop, loop, U_of, U_of, ← Real.exp_add]
    congr 1
    change -((1 : ℤ) * ζ) + _ = _
    push_cast; ring

theorem isCurve_loop (hζ : 0 < ζ) : (Quo.str hζ).IsCurve (KLt (-1)) (Quo.proj ∘ (loop : ℝ → Dom ζ)) := by
  refine isCurve_proj hζ continuous_loop fun s _ => ⟨1 / (2 * ζ), by positivity, fun s₁ h₁ s₂ h₂ h12 => ?_⟩
  have hd : ζ * (s₂ - s₁) < 1 := by
    have h3 : s₂ - s₁ < 1 / ζ := by
      have e : 1 / ζ = 1 / (2 * ζ) + 1 / (2 * ζ) := by field_simp; norm_num
      have := h₁.1.1; have := h₂.1.2; linarith
    calc ζ * (s₂ - s₁) < ζ * (1 / ζ) := mul_lt_mul_of_pos_left h3 hζ
      _ = 1 := by field_simp
  have hd0 : 0 < ζ * (s₂ - s₁) := mul_pos hζ (sub_pos.2 h12)
  have h2 : √(1 + (0 : ℝ) ^ 2 - -1) * √(1 + (0 : ℝ) ^ 2 - -1) = 2 := by rw [Real.mul_self_sqrt (by norm_num)]; norm_num
  have h2' : 0 < √(1 + (0 : ℝ) ^ 2 - -1) := Real.sqrt_pos.2 (by norm_num)
  have hc : (Real.exp (-(ζ * s₁)) * (-1 * Real.exp (- -(ζ * s₂))) + -1 * Real.exp (- -(ζ * s₁)) * Real.exp (-(ζ * s₂))) / 2 =
      -Real.cosh (ζ * (s₂ - s₁)) := by
    rw [Real.cosh_eq, show -(ζ * (s₂ - s₁)) = ζ * s₁ + -(ζ * s₂) by ring, show ζ * (s₂ - s₁) = -(ζ * s₁) + ζ * s₂ by ring,
      Real.exp_add, Real.exp_add, neg_neg, neg_neg]; ring
  have hc1 : 1 < Real.cosh (ζ * (s₂ - s₁)) := Real.one_lt_cosh.2 hd0.ne'
  have hc3 : Real.cosh (ζ * (s₂ - s₁)) < 3 := by
    rw [Real.cosh_eq]
    have a1 := Real.exp_lt_exp.2 hd
    have a2 : Real.exp (-(ζ * (s₂ - s₁))) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
    have a3 := Real.exp_one_lt_d9
    linarith
  rw [klt_iff]
  simp only [loop, X_of, Y_of, U_of, V_of]
  rw [hc]
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  have b1 : Real.exp (-(ζ * s₂)) < Real.exp (-(ζ * s₁)) := Real.exp_lt_exp.2 (by nlinarith)
  have b2 : Real.exp (- -(ζ * s₁)) < Real.exp (- -(ζ * s₂)) := Real.exp_lt_exp.2 (by nlinarith)
  nlinarith

/-- `1 − s` on `[0, 1]`. -/
def ramp (s : ℝ) : ℝ := max 0 (min 1 (1 - s))

theorem ramp_mem (s : ℝ) : ramp s ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem ramp_eq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ramp s = 1 - s := by
  rw [ramp, min_eq_right (by linarith [hs.1]), max_eq_right (by linarith [hs.2])]

/-- **A time-like curve from the black hole to the closed curve**: `y₁ = 0`, `y₂ = −1`, `t` from `τ` to `0`, where `1 < τ` and `τ² < 2`. -/
def fall (τ : ℝ) (hτ : τ ^ 2 < 2) (s : ℝ) : Dom ζ :=
  of 0 (Real.log (1 + ramp s * τ)) ((ramp s * τ) ^ 2 - 1) (by
    have h1 : ramp s ^ 2 ≤ 1 := by nlinarith [(ramp_mem s).1, (ramp_mem s).2]
    nlinarith [sq_nonneg τ, sq_nonneg (ramp s)])

theorem isCurve_fall (hζ : 0 < ζ) {τ : ℝ} (h0 : 0 < τ) (hτ : τ ^ 2 < 2) : (Quo.str hζ).IsCurve (KLt (-1)) (Quo.proj ∘ (fall τ hτ : ℝ → Dom ζ)) := by
  have hp : ∀ s, 0 < 1 + ramp s * τ := fun s => by have := mul_nonneg (ramp_mem s).1 h0.le; linarith
  have hr : Continuous ramp := by unfold ramp; fun_prop
  refine isCurve_proj hζ (continuous_of continuous_const ((continuous_const.add (hr.mul continuous_const)).log fun s => (hp s).ne')
    (by fun_prop) _) fun s _ => ⟨1, one_pos, fun s₁ h₁ s₂ h₂ h12 => ?_⟩
  rw [klt_iff]
  simp only [fall, X_of, Y_of, U_of, V_of, Real.exp_neg, Real.exp_log (hp _)]
  have e1 := ramp_eq h₁.2
  have e2 := ramp_eq h₂.2
  set a := ramp s₁ * τ with ha
  set b := ramp s₂ * τ with hb
  have hab : b < a := by rw [ha, hb, e1, e2]; nlinarith
  have hb0 : 0 ≤ b := mul_nonneg (ramp_mem s₂).1 h0.le
  have ha2 : a ^ 2 < 2 := by
    have : a ≤ τ := by rw [ha]; nlinarith [(ramp_mem s₁).2]
    nlinarith
  have va : (a ^ 2 - 1) * (1 + a)⁻¹ = a - 1 := by field_simp [(by linarith : (1 + a) ≠ 0)]; ring
  have vb : (b ^ 2 - 1) * (1 + b)⁻¹ = b - 1 := by field_simp [(by linarith : (1 + b) ≠ 0)]; ring
  rw [va, vb]
  set p := √(1 + (0 : ℝ) ^ 2 - (a ^ 2 - 1))
  set q := √(1 + (0 : ℝ) ^ 2 - (b ^ 2 - 1))
  have hp2 : p ^ 2 = 2 - a ^ 2 := by rw [Real.sq_sqrt (by nlinarith)]; ring
  have hq2 : q ^ 2 = 2 - b ^ 2 := by rw [Real.sq_sqrt (by nlinarith)]; ring
  have hp0 : 0 < p := Real.sqrt_pos.2 (by nlinarith)
  have hq0 : 0 < q := Real.sqrt_pos.2 (by nlinarith)
  have hpq : p < q := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_pos hp0 hq0, mul_nonneg hb0 (hb0.trans hab.le)]
  · nlinarith [sq_nonneg (q - p), sq_nonneg (a - b), mul_pos (sub_pos.2 hab) (sub_pos.2 hab)]
  · nlinarith [mul_pos hp0 (sub_pos.2 hab), mul_nonneg (hb0.trans hab.le) (sub_pos.2 hpq).le]

theorem fall_one (τ : ℝ) (hτ : τ ^ 2 < 2) : (fall τ hτ 1 : Dom ζ) = loop 0 := by
  have h : ramp 1 = 0 := by rw [ramp_eq (by simp)]; ring
  refine ext_coords ?_ ?_ ?_ <;> simp [fall, loop, h]

theorem S_fall_zero (τ : ℝ) (hτ : τ ^ 2 < 2) : (Quo.proj (fall τ hτ 0 : Dom ζ)).S = τ ^ 2 - 1 := by
  have h : ramp 0 = 1 := by rw [ramp_eq (by simp)]; ring
  rw [fall, S_proj_of, h]; ring

end Dom

/-! ## 7. The extended spacetime -/

theorem isSingularAdSSpacetime_quo {ζ : ℝ} (hζ : 0 < ζ) : IsSingularAdSSpacetime (Quo ζ) (Quo.str hζ) := by
  haveI := Quo.t2Space hζ
  refine ⟨⟨inferInstance, fun z => ?_⟩, fun z hz => absurd hz (by simp)⟩
  induction z using Quotient.inductionOn with | h q => ?_
  obtain ⟨ψ, h1, h2, -⟩ := Quo.exists_isIso_proj hζ q
  obtain ⟨e, he⟩ := (isTopologicalManifold_kModel.restrictOpens domOpens).exists_chart q
  refine ⟨ψ.symm.trans e, ?_⟩
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
  change Quo.proj q ∈ _
  rw [← h2]
  exact ⟨ψ.map_source h1, by rw [mem_preimage, ψ.left_inv h1]; exact he⟩

theorem proj_of_mem_box {ζ ρ : ℝ} (hρ : ρ ≤ 1) {y l s : ℝ} (hy : |y| < ρ) (hs : s < ρ) (h : s ≤ 1 + y ^ 2) :
    Quo.proj (Dom.of y l s h : Dom ζ) ∈ box ζ ρ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Quo.X_proj, Dom.X_of]; exact neg_neg_of_pos (Real.sqrt_pos.2 (by nlinarith [sq_nonneg y]))
  · rw [Quo.Y_proj, Dom.Y_of]; exact hy
  · rw [Dom.S_proj_of]; exact hs

/-- The piece of the extension is connected. -/
theorem isConnected_box {ζ ρ : ℝ} (h0 : 0 < ρ) (hρ : ρ ≤ 1) : IsConnected (box ζ ρ : Set (Quo ζ)) := by
  let K : Set (ℝ × ℝ × ℝ) := Ioo (-ρ) ρ ×ˢ (univ ×ˢ Iio ρ)
  have hK : IsConnected K := by
    refine Convex.isConnected ((convex_Ioo _ _).prod (convex_univ.prod (convex_Iio _))) ⟨(0, 0, 0), ⟨by linarith, h0⟩, trivial, h0⟩
  have hb : ∀ p : K, p.1.2.2 ≤ 1 + p.1.1 ^ 2 := fun p => by
    have h1 : p.1.2.2 < ρ := p.2.2.2
    nlinarith [sq_nonneg p.1.1]
  let f : K → Quo ζ := fun p => Quo.proj (Dom.of p.1.1 p.1.2.1 p.1.2.2 (hb p))
  have hf : Continuous f := continuous_quot_mk.comp (Dom.continuous_of (by fun_prop) (by fun_prop) (by fun_prop) _)
  haveI : ConnectedSpace K := isConnected_iff_connectedSpace.1 hK
  convert isConnected_range hf using 1
  ext z
  constructor
  · rintro ⟨h1, h2, h3⟩
    induction z using Quotient.inductionOn with | h q => ?_
    obtain ⟨h, e⟩ := Dom.eq_of q (le_of_lt h1)
    have h3' : (Quo.proj q).S < ρ := h3
    rw [Quo.S_proj] at h3'
    exact ⟨⟨(q.Y, Real.log q.U, q.U * q.V), abs_lt.1 h2, trivial, h3'⟩, congrArg Quo.proj e.symm⟩
  · rintro ⟨p, rfl⟩
    exact proj_of_mem_box hρ (abs_lt.2 p.2.1) p.2.2.2 _

namespace Datum

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {F : Set M} (D : Datum A F)

theorem nonempty_mid : Nonempty D.mid := by
  have h1 := D.ρ_pos
  have h2 := D.ρ_le
  obtain ⟨m, hm, -⟩ := D.exists_mid (z := Quo.proj (Dom.of 0 0 (D.ρ / 2) (by linarith)))
    (proj_of_mem_box h2 (by rw [abs_zero]; exact h1) (by linarith) _) (by rw [Dom.S_proj_of]; linarith)
  exact ⟨⟨m, hm⟩⟩

theorem emb₁ : (A.restrictOpens D.mid).IsIsoEmbedding (A.restrictOpens D.left) (opensIncl D.mid_le_left) := by
  haveI := D.nonempty_mid
  exact A.isIsoEmbedding_opensIncl D.mid_le_left

theorem emb₂ : (A.restrictOpens D.mid).IsIsoEmbedding ((Quo.str D.ζ_pos).restrictOpens (box D.ζ D.ρ)) D.j :=
  isIsometricEmbedding_restrict D.isIso_χ D.nonempty_mid (fun _ hm => (D.mid_mem hm).2.2.1) fun _ hm => (D.mid_mem hm).2.2.2

/-- **Its structure.** -/
def str : SingularKStructure (-1) D.Space := SingularChartStructure.glue D.emb₁ D.emb₂

/-- `M ∖ F` in it. -/
abbrev old : D.left → D.Space := Causal.Gluing.ι₁ _ _

/-- The piece of the extension in it. -/
abbrev new : box D.ζ D.ρ → D.Space := Causal.Gluing.ι₂ _ _

instance : Nonempty D.left := ⟨opensIncl D.mid_le_left D.nonempty_mid.some⟩
instance : Nonempty (box D.ζ D.ρ) := ⟨D.j D.nonempty_mid.some⟩

theorem isIsometricEmbedding_old : (A.restrictOpens D.left).IsIsometricEmbedding D.str D.old := isIsoEmbedding_glue_ι₁ D.emb₁ D.emb₂
theorem isIsometricEmbedding_new : ((Quo.str D.ζ_pos).restrictOpens (box D.ζ D.ρ)).IsIsometricEmbedding D.str D.new :=
  isIsoEmbedding_glue_ι₂ D.emb₁ D.emb₂

/-- **No singular point is added**: the singular set is that of `M ∖ F`. -/
theorem str_sing : D.str.sing = D.old '' {m | (m : M) ∈ A.sing} := by
  rw [str, glue_sing]
  have : ((Quo.str D.ζ_pos).restrictOpens (box D.ζ D.ρ)).sing = ∅ := by rw [restrictOpens_sing, Quo.str_sing]; rfl
  rw [this, image_empty, union_empty]; rfl

/-- `s > 0` on the glued part. -/
theorem S_j (o : D.mid) : 0 < (D.j o).1.S := (D.mid_coords o.2).2.2.1

theorem range_j : range D.j = {z | 0 < z.1.S} := by
  ext z
  constructor
  · rintro ⟨o, rfl⟩; exact D.S_j o
  · intro hz
    obtain ⟨m, hm, e⟩ := D.exists_mid z.2 hz
    exact ⟨⟨m, hm⟩, Subtype.ext e⟩

/-- A point beyond the horizon is not in `M ∖ F`. -/
theorem new_notMem_range_old {z : box D.ζ D.ρ} (hz : z.1.S ≤ 0) : D.new z ∉ range D.old := by
  rintro ⟨m, hm⟩
  obtain ⟨o, -, ho⟩ := (Causal.Gluing.ι₁_eq_ι₂_iff D.emb₁.isOpenEmbedding.injective D.emb₂.isOpenEmbedding.injective).1 hm
  exact absurd (D.S_j o) (not_lt.2 (ho ▸ hz))

/-- **It is Hausdorff.** The points of the horizon `s = 0` could only fail to be separated from points of the BTZ-like line, and these are in `F`. -/
theorem t2Space [T2Space M] : T2Space D.Space := by
  haveI := Quo.t2Space D.ζ_pos
  refine (t2Space_glue_iff D.emb₁ D.emb₂).2 ⟨inferInstance, inferInstance, ?_⟩
  rintro m z ⟨-, hz, h⟩
  rw [D.emb₂.isOpenEmbedding.isOpen_range.frontier_eq, D.range_j] at hz
  have hs1 : z.1.S ≤ 0 := not_lt.1 hz.2
  obtain ⟨b1, b2, b3⟩ := z.2
  have hSc : Continuous fun z : box D.ζ D.ρ => z.1.S := Quo.continuous_S.comp continuous_subtype_val
  have hs : z.1.S = 0 := by
    refine le_antisymm hs1 (not_lt.1 fun hlt => ?_)
    obtain ⟨o, -, ho⟩ := h univ univ_mem {w | w.1.S < 0} ((isOpen_lt hSc continuous_const).mem_nhds hlt)
    exact absurd (D.S_j o) (not_lt.2 (le_of_lt ho))
  set b := z.1.Y with hb
  -- the point of the line below `z`, and the point of `M` over it
  obtain ⟨l1, l2⟩ := x₀_linePt D.ζ_pos b
  have hg := D.good (linePt D.ζ_pos b) (by rw [l1]; exact neg_neg_of_pos (Real.sqrt_pos.2 (by positivity))) (by rw [l2]; exact b2)
    (by rw [l1, l2, neg_sq, Real.sq_sqrt (by positivity), sub_self, abs_zero]; exact D.ρ_pos)
  set m₀ := D.ψ.symm (linePt D.ζ_pos b)
  have hm₀ : m₀ ∈ F := by
    refine hg.2.2 ((D.isIso.1 m₀ (D.ψ.map_target hg.1)).1 ?_)
    rw [D.ψ.right_inv hg.1, D.sing_ℬ]; exact Or.inr (linePt_mem _ _)
  have hne : (m : M) ≠ m₀ := fun e => m.2 (e ▸ hm₀)
  obtain ⟨O, O', hO, hO', hmO, hmO', hd⟩ := t2_separation hne
  obtain ⟨δ, hδ, hbox⟩ := exists_box D.ζ_pos b ((D.ψ.continuousAt_symm hg.1).preimage_mem_nhds (hO'.mem_nhds hmO'))
  have hYc : Continuous fun z : box D.ζ D.ρ => z.1.Y := Quo.continuous_Y.comp continuous_subtype_val
  obtain ⟨o, ho1, ho2⟩ := h _ (continuous_subtype_val.continuousAt.preimage_mem_nhds (hO.mem_nhds hmO)) {w | |w.1.Y - b| < δ ∧ |w.1.S| < δ}
    (((isOpen_lt (hYc.sub continuous_const).abs continuous_const).inter (isOpen_lt hSc.abs continuous_const)).mem_nhds
      ⟨by show |z.1.Y - b| < δ; rw [sub_self, abs_zero]; exact hδ, by show |z.1.S| < δ; rw [hs, abs_zero]; exact hδ⟩)
  obtain ⟨e1, e2, e3, e4⟩ := D.mid_coords o.2
  have h5 : D.ψ.symm (D.ψ o.1) ∈ O' := hbox _ (e1 ▸ (D.mid_mem o.2).2.2.2.1) (e2 ▸ ho2.1) (e4 ▸ ho2.2)
  rw [D.ψ.left_inv (D.mid_mem o.2).1] at h5
  exact Set.disjoint_left.1 hd ho1 h5

/-- **If `M` is a singular AdS spacetime, so is the extension.** -/
theorem isSingularAdSSpacetime (hM : IsSingularAdSSpacetime M A) : IsSingularAdSSpacetime D.Space D.str := by
  haveI := hM.1.t2Space
  exact SurgeryExample.isSingularKSpacetime_glue D.emb₁ D.emb₂ D.t2Space (hM.restrictOpens _) ((isSingularAdSSpacetime_quo D.ζ_pos).restrictOpens _)

theorem connectedSpace [ConnectedSpace D.left] : ConnectedSpace D.Space := by
  haveI : ConnectedSpace (box D.ζ D.ρ) := isConnected_iff_connectedSpace.1 (isConnected_box D.ρ_pos D.ρ_le)
  have h1 := isConnected_range (Causal.Gluing.continuous_ι₁ : Continuous D.old)
  have h2 := isConnected_range (Causal.Gluing.continuous_ι₂ : Continuous D.new)
  obtain ⟨o⟩ := D.nonempty_mid
  have h3 := h1.union ⟨D.old (opensIncl D.mid_le_left o), mem_range_self _, by rw [old, Causal.Gluing.ι₁_j₁]; exact mem_range_self _⟩ h2
  rw [Causal.Gluing.range_ι₁_union_range_ι₂] at h3
  exact connectedSpace_iff_univ.2 h3

/-- A time-like curve of the extension that stays in the piece is one of the spacetime. -/
theorem isCurve_new {c : ℝ → box D.ζ D.ρ} (hc : (Quo.str D.ζ_pos).IsCurve (KLt (-1)) fun s => (c s).1) : D.str.IsCurve (KLt (-1)) (D.new ∘ c) := by
  obtain ⟨φ, h1, h2, h3⟩ := D.isIsometricEmbedding_new
  rw [← h2]
  exact h3.isCurve (isKInvariant_klt (-1)) (((Quo.str D.ζ_pos).isCurve_restrictOpens_iff (isKInvariant_klt (-1))).2 hc) fun s _ => h1 ▸ mem_univ _

/-- The closed curve in the piece. -/
def loopIn (s : ℝ) : box D.ζ D.ρ := ⟨Quo.proj (Dom.loop s), proj_of_mem_box D.ρ_le (by rw [abs_zero]; exact D.ρ_pos) (by linarith [D.ρ_pos]) _⟩

theorem S_loopIn (s : ℝ) : (D.loopIn s).1.S = -1 := Dom.S_proj_of _

/-- **A closed time-like curve**, without singular point, that does not meet `M ∖ F`. -/
theorem isClosedCurve : D.str.IsClosedCurve (KLt (-1)) (D.new ∘ D.loopIn) ∧ (∀ s, D.new (D.loopIn s) ∉ range D.old) ∧ ∀ s, D.new (D.loopIn s) ∉ D.str.sing := by
  have h1 : ∀ s, D.new (D.loopIn s) ∉ range D.old := fun s => D.new_notMem_range_old (by rw [S_loopIn]; norm_num)
  refine ⟨⟨D.isCurve_new (Dom.isCurve_loop D.ζ_pos), ?_, 0, by simp, 1 / 2, by norm_num, fun h => ?_⟩, h1, fun s h => ?_⟩
  · refine congrArg D.new (Subtype.ext ?_)
    have := Dom.smul_loop (ζ := D.ζ) 0
    rw [zero_add] at this
    change Quo.proj (Dom.loop 0) = Quo.proj (Dom.loop 1)
    rw [← this]; exact (orbitMk_smul _ _).symm
  · have h2 := Causal.Gluing.injective_ι₂ D.emb₁.isOpenEmbedding.injective D.emb₂.isOpenEmbedding.injective h
    obtain ⟨n, hn⟩ := exists_smul_eq_of_orbitMk_eq (congrArg Subtype.val h2 : Quo.proj (Dom.loop 0) = Quo.proj (Dom.loop (1 / 2)))
    have h3 := Dom.rap_smul n (Dom.loop 0 : Dom D.ζ)
    rw [hn] at h3
    simp only [Dom.rap, Dom.loop, Dom.U_of, Real.log_exp] at h3
    have h4 : ((n.toAdd : ℤ) : ℝ) = 1 / 2 := by
      refine mul_right_cancel₀ D.ζ_pos.ne' ?_; linarith
    have h5 : ((2 * n.toAdd : ℤ) : ℝ) = (1 : ℤ) := by push_cast; rw [h4]; norm_num
    have := Int.cast_injective h5
    omega
  · rw [str_sing] at h
    obtain ⟨m, -, hm⟩ := h
    exact h1 s ⟨m, hm⟩

/-- **The closed curve is in the future of a point of `M ∖ F`**: a time-like curve goes from that point, through the horizon, to it. -/
theorem exists_fall : ∃ m : D.left, (m : M) ∉ A.sing ∧ D.new (D.loopIn 0) ∈ D.str.chronFuture (D.old m) := by
  have h0 := D.ρ_pos
  have h1 := D.ρ_le
  set τ := √(1 + D.ρ / 2) with hτ
  have hτ2 : τ ^ 2 = 1 + D.ρ / 2 := Real.sq_sqrt (by linarith)
  have hτ0 : 0 < τ := Real.sqrt_pos.2 (by linarith)
  have hτ3 : τ ^ 2 < 2 := by rw [hτ2]; linarith
  have hb : ∀ s, Quo.proj (Dom.fall τ hτ3 s : Dom D.ζ) ∈ box D.ζ D.ρ := fun s => by
    refine proj_of_mem_box h1 (by rw [abs_zero]; exact h0) ?_ _
    have h2 : Dom.ramp s ^ 2 ≤ 1 := by nlinarith [(Dom.ramp_mem s).1, (Dom.ramp_mem s).2]
    nlinarith [sq_nonneg τ, sq_nonneg (Dom.ramp s)]
  have hS : 0 < (Quo.proj (Dom.fall τ hτ3 0 : Dom D.ζ)).S := by rw [Dom.S_fall_zero, hτ2]; linarith
  have h3 : (⟨_, hb 0⟩ : box D.ζ D.ρ) ∈ range D.j := by rw [range_j]; exact hS
  obtain ⟨o, ho⟩ := h3
  refine ⟨opensIncl D.mid_le_left o, fun h => ?_, D.new ∘ (fun s => ⟨_, hb s⟩ : ℝ → box D.ζ D.ρ), D.isCurve_new (Dom.isCurve_fall D.ζ_pos hτ0 hτ3), ?_, ?_⟩
  · have h4 := (D.isIso_χ.1 o.1 (D.mid_mem o.2).2.2.1).2 h
    simp at h4
  · rw [old, Causal.Gluing.ι₁_j₁, ho]; rfl
  · exact congrArg D.new (Subtype.ext (congrArg Quo.proj (Dom.fall_one τ hτ3)))

end Datum

/-! ## 8. The extension beyond a part of a future BTZ-like line -/

/-- `M ∖ F`, as an open set. -/
abbrev without {M : Type*} [TopologicalSpace M] {F : Set M} (hF : IsClosed F) : Opens M := ⟨Fᶜ, hF.isOpen_compl⟩

/-- **The extension.** `M` a singular AdS spacetime, `x` a point of a future BTZ-like line, `F ⊂ M` closed and equal to the singular set near `x`, with `M ∖ F` connected.
There are a connected singular AdS spacetime `N` and an isometric embedding `i : M ∖ F → N`, such that the singular points of `N` are the images of those of `M ∖ F`, and `N` has a closed time-like curve,
which meets no point of `i(M ∖ F)` and is in the future of one. -/
theorem exists_extension.{u} {M : Type u} [TopologicalSpace M] {A : SingularKStructure (-1) M} (hM : IsSingularAdSSpacetime M A) {F : Set M} (hF : IsClosed F) (hFc : IsConnected Fᶜ) {x : M}
    {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData} (h : A.IsSingLinePointVia x Δ) (hC : C.HasType .btzFuture) (hx : ∀ᶠ m in 𝓝 x, m ∈ F ↔ m ∈ A.sing) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (𝒩 : SingularKStructure (-1) N) (i : without hF → N),
      IsSingularAdSSpacetime N 𝒩 ∧ ConnectedSpace N ∧ (A.restrictOpens (without hF)).IsIsometricEmbedding 𝒩 i ∧
      𝒩.sing = i '' {m : without hF | (m : M) ∈ A.sing} ∧
      ∃ γ : ℝ → N, 𝒩.IsClosedCurve (KLt (-1)) γ ∧ (∀ s, γ s ∉ range i ∧ γ s ∉ 𝒩.sing) ∧
        ∃ m : without hF, (m : M) ∉ A.sing ∧ γ 0 ∈ 𝒩.chronFuture (i m) := by
  obtain ⟨D⟩ := exists_datum hF h hC hx
  haveI : ConnectedSpace D.left := isConnected_iff_connectedSpace.1 hFc
  exact ⟨D.Space, inferInstance, D.str, D.old, D.isSingularAdSSpacetime hM, D.connectedSpace, D.isIsometricEmbedding_old, D.str_sing,
    _, D.isClosedCurve.1, fun s => ⟨D.isClosedCurve.2.1 s, D.isClosedCurve.2.2 s⟩, D.exists_fall⟩

/-! ## 9. Two particles, a future BTZ-like line, and a closed time-like curve -/

section Three

open HSTri GottHole

/-- The closed ray `{[v, r] : a ≤ r}` of `e(Σ)`. -/
def rayFrom {S : Type*} (v : S) (a : ℝ≥0) : Set (Susp S) := {z | a ≤ z.r ∧ z.dir = v}

theorem isClosed_rayFrom {S : Type*} [TopologicalSpace S] [T1Space S] (v : S) {a : ℝ≥0} (ha : 0 < a) : IsClosed (rayFrom v a) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  by_cases h : z.r < a
  · exact mem_of_superset ((isOpen_lt Susp.continuous_r continuous_const).mem_nhds h) fun w hw hw' => not_lt.2 hw'.1 hw
  · have h1 := not_lt.1 h
    have h2 : z.dir ≠ v := fun e => hz ⟨h1, e⟩
    exact mem_of_superset ((Susp.continuousAt_dir (ha.trans_le h1)).preimage_mem_nhds (isOpen_ne.mem_nhds h2)) fun w hw hw' => hw hw'.2

/-- `e(Σ)` without a closed ray is connected: it is star-shaped about the vertex. -/
theorem isConnected_compl_rayFrom {S : Type*} [TopologicalSpace S] (v : S) {a : ℝ≥0} (ha : 0 < a) : IsConnected (rayFrom v a)ᶜ := by
  have h0 : ∀ σ : S, Susp.mk (σ, 0) ∈ (rayFrom v a)ᶜ := fun σ h => not_lt.2 h.1 ha
  refine ⟨⟨_, h0 v⟩, isPreconnected_of_forall (Susp.mk (v, 0)) fun z hz => ?_⟩
  obtain ⟨⟨σ, r⟩, rfl⟩ := Susp.mk_surjective z
  refine ⟨(fun t : ℝ≥0 => Susp.mk (σ, t)) '' Icc 0 r, ?_, ⟨0, ⟨le_rfl, (zero_le)⟩, Susp.eq_of_mem_O (Susp.mk_mem_O.2 rfl) (Susp.mk_mem_O.2 rfl)⟩,
    ⟨r, ⟨(zero_le), le_rfl⟩, rfl⟩, isPreconnected_Icc.image _ (Susp.continuous_mk.comp (by fun_prop)).continuousOn⟩
  rintro _ ⟨t, ht, rfl⟩ ⟨h1, h2⟩
  have ht0 : 0 < t := ha.trans_le h1
  rw [Susp.dir_mk_of_pos (q := (σ, t)) ht0] at h2
  exact hz ⟨h1.trans ht.2, by rw [Susp.dir_mk_of_pos (q := (σ, r)) (ht0.trans_le ht.2)]; exact h2⟩

/-- The half-lines of `e(Σ)` over the three vertices; the one over `v₀` is kept for `r < 1` only. -/
def seg (k : Fin 3) : Set (Susp Dbl) := (fun r : ℝ≥0 => Susp.mk (vertex k, r)) '' (if k = 0 then Ioo 0 1 else Ioi 0)

theorem seg_pos {k : Fin 3} {r : ℝ≥0} (h : r ∈ (if k = 0 then Ioo 0 1 else Ioi 0 : Set ℝ≥0)) : 0 < r := by
  split_ifs at h
  exacts [h.1, h]

theorem isConnected_seg (k : Fin 3) : IsConnected (seg k) := by
  refine IsConnected.image ?_ _ (Susp.continuous_mk.comp (by fun_prop)).continuousOn
  split_ifs
  exacts [isConnected_Ioo one_pos, isConnected_Ioi]

theorem seg_subset (k : Fin 3) : seg k ⊆ (rayFrom (vertex 0) 1)ᶜ := by
  rintro _ ⟨r, hr, rfl⟩ ⟨h1, h2⟩
  rw [Susp.dir_mk_of_pos (q := (vertex k, r)) (seg_pos hr)] at h2
  obtain rfl := vertex_injective h2
  rw [if_pos rfl] at hr
  exact not_lt.2 h1 hr.2

/-- The part of the future BTZ-like line that is taken away. -/
def cut : Set (Susp Dbl) := rayFrom (vertex 0) 1

theorem isClosed_cut : IsClosed cut := isClosed_rayFrom _ one_pos

/-- `e(Σ)` without it. -/
abbrev kept : Opens (Susp Dbl) := without isClosed_cut

variable (T : HoleTriangle)

/-- **Two massive particles, a future BTZ-like line, all three causal, and a closed time-like curve** (`colI_v1.tex` l.1399–1402, for the massive pair, in the sense of the module docstring).
For every triangle `T` with a vertex `v₀ ∈ dS²` and two vertices `v₁, v₂ ∈ ℍ²₋`, let `e(Σ)` be the spacetime of `GX.GottHole.HoleTriangle.collision`: two particles that collide and form a black hole. It has no closed causal curve in its regular part.
Take away the part `{[v₀, r] : r ≥ 1}` of the future BTZ-like line. There are a connected singular AdS spacetime `N` and an isometric embedding `i` in `N` of `e(Σ)` without `{[v₀, r] : r ≥ 1}`, such that:
the singular set of `N` is a point `p`, an interaction, and three disjoint singular lines `ℓ₀`, `ℓ₁`, `ℓ₂`, and every singular line is in one of them; `ℓ₁` and `ℓ₂` are time-like, of cone angles `2α₁`, `2α₂ < 2π`, and `ℓ₀` is future BTZ-like; the three are causal (`IsCausalLine`);
the open set `i(…)`, which contains them, contains no closed causal curve without singular point; and `N` has a closed time-like curve, disjoint from `i(…)`, so from all the singular lines, and in the future of a point of `i(…)`. -/
theorem three_lines : ∃ B : LiftedSingularHSStructure Dbl, B.toSingular = T.double ∧ IsLiftedSingularHSSurface Dbl B ∧ ¬ (B.kSuspStructure (-1)).HasRegCCC ∧
    ∃ (N : Type) (_ : TopologicalSpace N) (𝒩 : SingularKStructure (-1) N)
      (i : kept → N) (p : N) (ℓ : Fin 3 → Set N),
      IsSingularAdSSpacetime N 𝒩 ∧ ConnectedSpace N ∧
      ((B.kSuspStructure (-1)).restrictOpens kept).IsIsometricEmbedding 𝒩 i ∧
      (∀ k, ℓ k = i '' {z : kept | z.1 ∈ seg k}) ∧ (∀ z : kept, z.1 ∈ (Susp.O : Set (Susp Dbl)) → i z = p) ∧
      𝒩.sing = insert p (⋃ k, ℓ k) ∧ 𝒩.IsInteraction p ∧ Pairwise (Function.onFun Disjoint ℓ) ∧
      (∀ k, 𝒩.IsSingularLine (ℓ k)) ∧ (∀ ℓ', 𝒩.IsSingularLine ℓ' → ∃ k, ℓ' ⊆ ℓ k) ∧
      (∀ k, k ≠ 0 → ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), Causal.Flat.minkQ (C.pt : 𝕄) < 0 ∧ C.coneAngle = 2 * T.angle k ∧ C.coneAngle < 2 * π ∧
        C.IsCausalLine ∧ ∀ y ∈ ℓ k, 𝒩.IsSingLinePointVia y Δ) ∧
      (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), C.HasType .btzFuture ∧ C.IsCausalLine ∧ ∀ y ∈ ℓ 0, 𝒩.IsSingLinePointVia y Δ) ∧
      (∀ γ : ℝ → N, 𝒩.IsClosedCurve (KLe (-1)) γ → (∀ s ∈ Icc (0 : ℝ) 1, γ s ∉ 𝒩.sing) → ∃ s ∈ Icc (0 : ℝ) 1, γ s ∉ range i) ∧
      ∃ γ : ℝ → N, 𝒩.IsClosedCurve (KLt (-1)) γ ∧ (∀ s, γ s ∉ range i ∧ γ s ∉ 𝒩.sing) ∧ ∃ m : kept, m.1 ∉ (B.kSuspStructure (-1)).sing ∧ γ 0 ∈ 𝒩.chronFuture (i m) := by
  obtain ⟨⟨B, hB, hB'⟩, H⟩ := T.collision
  have hO : Susp.mk (vertex 0, 0) ∈ (Susp.O : Set (Susp Dbl)) := Susp.mk_mem_O.2 rfl
  obtain ⟨hs, H1, -, -, -, -, -⟩ := H B hB hB' _ hO
  obtain ⟨H2, H3, H4, H5⟩ := H1 (-1)
  have hM : IsSingularAdSSpacetime (Susp Dbl) (B.kSuspStructure (-1)) := by
    exact LiftedSingularHSStructure.isSingularKSpacetime (-1) hB' homeoSph2
  obtain ⟨L₀, _, C₀, Δ₀, h1, h2⟩ := H3
  have hv : ∀ k, vertex k ∈ B.sing := fun k => hs ▸ mem_range_self k
  have hsing : ∀ z : Susp Dbl, z ∈ (B.kSuspStructure (-1)).sing ↔ z.r = 0 ∨ ∃ k, z.dir = vertex k := fun z => by
    obtain ⟨⟨σ, r⟩, rfl⟩ := Susp.mk_surjective z
    rcases eq_zero_or_pos r with h | h
    · exact ⟨fun _ => Or.inl h, fun _ => Or.inl (Susp.mk_mem_O.2 h)⟩
    · rw [show Susp.mk (σ, r) ∈ (B.kSuspStructure (-1)).sing ↔ _ from B.mk_mem_kSuspSing_iff (q := (σ, r)) h, Susp.dir_mk_of_pos (q := (σ, r)) h, hs]
      refine ⟨fun ⟨k, hk⟩ => Or.inr ⟨k, hk.symm⟩, fun h' => h'.elim (fun h' => absurd h' h.ne') fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩
  -- near `[v₀, 2]` the cut ray is the singular set
  have hnear : ∀ᶠ z in 𝓝 (Susp.mk (vertex 0, (2 : ℝ≥0))), z ∈ cut ↔ z ∈ (B.kSuspStructure (-1)).sing := by
    have hd : (Susp.mk (vertex 0, (2 : ℝ≥0))).dir = vertex 0 := Susp.dir_mk_of_pos (q := (vertex 0, (2 : ℝ≥0))) two_pos
    have e1 : ∀ᶠ z : Susp Dbl in 𝓝 (Susp.mk (vertex 0, (2 : ℝ≥0))), 1 < z.r :=
      (isOpen_lt continuous_const Susp.continuous_r).mem_nhds (show (1 : ℝ≥0) < 2 from one_lt_two)
    have e2 : ∀ k : Fin 3, k ≠ 0 → ∀ᶠ z : Susp Dbl in 𝓝 (Susp.mk (vertex 0, (2 : ℝ≥0))), z.dir ≠ vertex k := fun k hk =>
      (Susp.continuousAt_dir (a := Susp.mk (vertex 0, (2 : ℝ≥0))) (show (0 : ℝ≥0) < 2 from two_pos)).eventually (isOpen_ne.mem_nhds (by rw [hd]; exact vertex_injective.ne hk.symm))
    filter_upwards [e1, e2 1 (by decide), e2 2 (by decide)] with z h3 h4 h5
    rw [hsing]
    refine ⟨fun h => Or.inr ⟨0, h.2⟩, fun h => ⟨h3.le, ?_⟩⟩
    rcases h with h | ⟨k, hk⟩
    · exact absurd h (one_pos.trans h3).ne'
    · fin_cases k
      exacts [hk, absurd hk h4, absurd hk h5]
  obtain ⟨N, _, 𝒩, i, k1, k2, k3, k4, γ, k5, k6, k7⟩ := exists_extension hM isClosed_cut (isConnected_compl_rayFrom _ one_pos) (h2 2 two_pos) h1 hnear
  have hiU : ((B.kSuspStructure (-1)).restrictOpens kept).IsIsoEmbedding 𝒩 i := k3
  have hinj : Function.Injective i := hiU.isOpenEmbedding.injective
  -- the vertex
  have hvU : Susp.mk (vertex 0, 0) ∈ kept := fun h => not_lt.2 h.1 one_pos
  have hpO : ∀ z : kept, z.1 ∈ (Susp.O : Set (Susp Dbl)) → i z = i ⟨_, hvU⟩ := fun z hz => congrArg i (Subtype.ext (Susp.eq_of_mem_O hz hO))
  have hint : 𝒩.IsInteraction (i ⟨_, hvU⟩) := by
    haveI : Nonempty kept := ⟨⟨_, hvU⟩⟩
    refine (CollisionCauchy.isInteraction_iff_of_embedding k3 _).1 ?_
    exact (CollisionCauchy.isInteraction_iff_of_embedding (isIsometricEmbedding_restrictOpens (B.kSuspStructure (-1)) kept) _).2 H4
  have hlink : ∀ {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData} (k : Fin 3),
      (∀ r : ℝ≥0, 0 < r → (B.kSuspStructure (-1)).IsSingLinePointVia (Susp.mk (vertex k, r)) Δ) →
        ∀ y ∈ i '' {z : kept | z.1 ∈ seg k}, 𝒩.IsSingLinePointVia y Δ := by
    intro L _ C Δ k h y hy
    obtain ⟨⟨_, hzU⟩, ⟨r, hr, rfl⟩, rfl⟩ := hy
    exact IsIsoEmbedding.isSingLinePointVia hiU (IsSingLinePointVia.restrictOpens (h r (seg_pos hr)))
  -- where the singular points are
  have hseg : ∀ (z : kept) (k : Fin 3), 0 < z.1.r → z.1.dir = vertex k → z.1 ∈ seg k := by
    rintro ⟨z, hz⟩ k h0 hd
    obtain ⟨⟨σ, r⟩, rfl⟩ := Susp.mk_surjective z
    have hd' := hd
    rw [Susp.dir_mk_of_pos (q := (σ, r)) h0] at hd'
    obtain rfl : σ = vertex k := hd'
    refine ⟨r, ?_, rfl⟩
    by_cases hk : k = 0
    · subst hk; rw [if_pos rfl]; exact ⟨h0, not_le.1 fun h => hz ⟨h, hd⟩⟩
    · rw [if_neg hk]; exact h0
  have hsegd : ∀ (z : Susp Dbl) (k : Fin 3), z ∈ seg k → 0 < z.r ∧ z.dir = vertex k := by
    rintro _ k ⟨r, hr, rfl⟩
    exact ⟨seg_pos hr, Susp.dir_mk_of_pos (q := (vertex k, r)) (seg_pos hr)⟩
  have hsub : ∀ k, i '' {z : kept | z.1 ∈ seg k} ⊆ 𝒩.sing := by
    rintro k _ ⟨z, hz, rfl⟩
    rw [k4]; exact ⟨z, (hsing z.1).2 (Or.inr ⟨k, (hsegd _ _ hz).2⟩), rfl⟩
  have hcl : ∀ {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}, Causal.Flat.minkQ (C.pt : 𝕄) < 0 → C.IsCausalLine := by
    intro L _ C h
    obtain ⟨b, hb⟩ := C.exists_linkType_timelike h
    rw [GammaLinkCircle.isCausalLine_iff, hb]
    exact ⟨by simp, fun h => h⟩
  refine ⟨B, hB, hB', H5, N, inferInstance, 𝒩, i, i ⟨_, hvU⟩, fun k => i '' {z : kept | z.1 ∈ seg k}, k1, k2, k3, fun _ => rfl, hpO, ?_, hint, ?_, ?_, ?_, ?_, ?_, ?_, γ, k5, k6, k7⟩
  · ext y
    constructor
    · intro hy
      rw [k4] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      rcases eq_zero_or_pos z.1.r with h | h
      · exact Or.inl (hpO z h)
      · obtain ⟨k, hk⟩ := ((hsing z.1).1 hz).resolve_left h.ne'
        exact Or.inr (mem_iUnion.2 ⟨k, z, hseg z k h hk, rfl⟩)
    · rintro (rfl | hy)
      · exact hint.1
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hy; exact hsub k hk
  · intro k l hkl
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
    obtain rfl := hinj h
    exact hkl (vertex_injective ((hsegd _ _ hz).2.symm.trans (hsegd _ _ hw).2))
  · intro k
    refine ⟨?_, hsub k, fun y hy => ⟨hsub k hy, ?_⟩⟩
    · refine IsConnected.image ?_ _ hiU.isOpenEmbedding.continuous.continuousOn
      exact (isConnected_seg k).preimage_of_isOpenMap Subtype.val_injective kept.2.isOpenMap_subtype_val (by rw [Subtype.range_val]; exact seg_subset k)
    · by_cases hk : k = 0
      · subst hk; exact ⟨L₀, _, C₀, Δ₀, hlink 0 h2 y hy⟩
      · obtain ⟨L, _, C, Δ, -, -, -, h⟩ := H2 k hk
        exact ⟨L, _, C, Δ, hlink k h y hy⟩
  · intro ℓ' hℓ
    have hr : ℓ' ⊆ range i := fun y hy => by
      have := hℓ.2.1 hy
      rw [k4] at this
      exact image_subset_range _ _ this
    have hc := (hℓ.1.preimage_of_isOpenMap hinj hiU.isOpenEmbedding.isOpenMap hr).image (Subtype.val : kept → Susp Dbl) continuous_subtype_val.continuousOn
    obtain ⟨z₀, hz₀⟩ := hc.1
    have hO' : ∀ z ∈ (Subtype.val : kept → Susp Dbl) '' (i ⁻¹' ℓ'), z ∉ (Susp.O : Set (Susp Dbl)) := by
      rintro _ ⟨z, hz, rfl⟩ h
      exact hint.2 ℓ' hℓ (hpO z h ▸ hz)
    obtain ⟨j1, j2⟩ := BigBangFuture.subset_ray_of_isPreconnected hB' (κ := -1) hc.2 (by
      rintro _ ⟨z, hz, rfl⟩
      have := hℓ.2.1 hz
      rw [k4] at this
      obtain ⟨w, hw, e⟩ := this
      exact hinj e ▸ hw) hO' hz₀
    rw [hs] at j1
    obtain ⟨k, hk⟩ := j1
    refine ⟨k, fun y hy => ?_⟩
    obtain ⟨z, rfl⟩ := hr hy
    obtain ⟨j3, j4⟩ := LiftedSingularHSStructure.mem_suspCone_iff.1 (j2 ⟨z, hy, rfl⟩)
    exact ⟨z, hseg z k j3 (Eq.trans j4 hk.symm), rfl⟩
  · intro k hk
    obtain ⟨L, _, C, Δ, h3, h4, -, h⟩ := H2 k hk
    exact ⟨L, _, C, Δ, h4, h3, by rw [h3]; linarith [(T.angle_mem hk).2], hcl h4, hlink k h⟩
  · exact ⟨L₀, _, C₀, Δ₀, h1, GammaLinkCircle.btz_isCausalLine (Or.inr h1), hlink 0 h2⟩
  · intro c hc hreg
    by_contra hcon
    push Not at hcon
    obtain ⟨φ, f1, f2, f3⟩ := k3
    have ht : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ φ.symm.source := fun s hs => by
      obtain ⟨z, hz⟩ := hcon s hs
      rw [← hz, ← f2]; exact φ.map_source (f1 ▸ mem_univ z)
    obtain ⟨χ, g1, g2, g3⟩ := isIsometricEmbedding_restrictOpens (B.kSuspStructure (-1)) kept (h := ⟨⟨_, hvU⟩⟩)
    have h6 := f3.symm.isClosedCurve (isKInvariant_kle (-1)) hc ht
    refine H5 ⟨_, g3.isClosedCurve (isKInvariant_kle (-1)) h6 fun s _ => g1 ▸ mem_univ _, fun s hs h => ?_⟩
    have h7 := (g3.1 _ (g1 ▸ mem_univ _)).1 h
    exact hreg s hs ((f3.symm.1 _ (ht s hs)).1 h7)

/-- **Instance**: the triangle of Gott's pair, two cone angles `π`, relative rapidity `1`. -/
theorem nonempty_holeTriangle : Nonempty HoleTriangle := ⟨gottTriangle 1 one_pos⟩

end Three

end BTZExtension

end GX
