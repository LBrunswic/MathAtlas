import GX.BBS.BordGH
import GX.BBS.ClosureAchronal
import GX.BBS.FutPastConverseAll
import GX.BBS.ParticleStructure

/-!
# BBS § 6, chronal neighbours: at `κ = −1` every point of a particle structure lies in `Z⁻ ∩ Z⁺` for every Causality extending its precausality; `bbscor:bordgh` with its hypothesis `hZ` discharged for particle-structure targets

Target `T-bbs-s6-chronal-neighbours` (`roadmap/roadmap.toml`; research target, `papers/bbs/NOTES-3+1.md`
N20 § 5; DEC-213, DEC-214, DEC-276 (a)). No label of its own: the corollary is a strengthening of
`GX.SingularChartStructure.IsCauchyEmbeddingFor.bordgh` (`bbscor:bordgh`, marked in `GX.BBS.BordGH`
under DEC-276), whose hypothesis `hZ : i '' S ⊆ D.Zminus ∩ D.Zplus` is lean-causal's own predicate
(`Causal.Causality.Zplus`, `Properties.lean`: every neighbourhood of `p` meets `I⁺(p)`). Imports the
strict `GX.BBS.BordGH`, `GX.BBS.ClosureAchronal`, `GX.BBS.FutPastConverseAll`,
`GX.BBS.ParticleStructure` (DEC-33: no `Causal.*` import). **0 `sorry`**, standard axioms only.
Nothing is marked: the target has no label.

## Main declarations

* § 1, the AdS time rotation `kRot (Circle.exp θ)` (`GX.kRot`, KappaModel) on a point `a` of `X₋₁`:
  `GX.kRot_exp_apply`, `GX.kRot_exp_mem_kModel`, `GX.klt_kRot_exp` (`a ≪ R_θ a` in the local
  relation `KLt (−1)` for `0 < sin θ` and `(1 − cos θ)(a₀² + a_t²) < 2`), and
  `GX.exists_klt_near_right`, `GX.exists_klt_near_left`: arbitrarily close to every point of `X₋₁`
  there are points of its local chronological future and past.
* § 2, regular points (every singular `(−1)`-structure, every Causality `D` with
  `D.toPrecausality = A.precausality`): `…mem_Zplus_of_notMem_sing`, `…mem_Zminus_of_notMem_sing`
  (a short chord in a chart, `GX.hasChords_neg`, `curveJoin_chord`).
* § 3, singular points read at a vertex: `…IsSingLinePointVia.mem_Zplus` (resp. `mem_Zminus`) when
  `ℍ⁺(𝔢(L))` (resp. `ℍ⁻(𝔢(L))`) is non-empty (`futIn_ball_eq_all`), so for every link type with a
  local future (past), not only time-like ones; `GX.GammaLinkCircle.DevData.hypPart_nonempty_of_timelike`
  (`Q(p) < 0`: both are non-empty, `hypPart_count`).
* § 4, **the statement**: `…IsParticleStructure.mem_Zminus_inter_Zplus` (every point) and
  **the corollary** `…IsCauchyEmbeddingFor.bordgh_of_isParticleStructure` (`bordgh` with `hZ`
  dropped for a particle-structure target, `κ = −1`).
* § 5, instances: `GX.adsCover_mem_Zminus_inter_Zplus` (`ũAdS₃` with its § 6 Causality, every point),
  `GX.exists_singular_mem_Zminus_inter_Zplus` (the elliptic local model `e(𝔢(L))` of cone angle `π`,
  singular set non-empty, every point, its singular points included).

## Hypothesis checklist

| roadmap row (N20 § 5) | here |
|---|---|
| `κ = −1` | ✓ (the time rotation and `futIn_ball_eq_all` are `κ = −1` tools) |
| « every point of a particle structure » | ✓ `IsParticleStructure`; generalised: regular points of any singular `(−1)`-structure, vertex readings with a non-empty `ℍ^±(𝔢(L))` of any link type |
| « every Causality `C` extending `A.precausality` » | ✓ `D.toPrecausality = A.precausality` |
| corollary: `bordgh` with `hZ` dropped | ✓ `bordgh_of_isParticleStructure`, the other hypotheses of `bordgh` unchanged (Hausdorff, second countable, `D` causal, local push-up) |

## SCOPE (disclosed)

* The route of the roadmap row is followed with one change at regular points: the time-like
  geodesic `t ↦ cos t · q + sin t · v` is replaced by the AdS time rotation `kRot (Circle.exp θ)` of
  the `(x₀, t)`-plane (KappaModel), which is a time-like curve through `q` of the same kind (the
  orbit of the Killing field `J` defining the time orientation); only its end is used, joined to
  `q` by a chord (`hasChords_neg`).
* Nothing about local push-up (T-bbs-s6-pushup): `bordgh_of_isParticleStructure` still assumes it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal `51cbb00`.
-/

noncomputable section

open Set Filter Topology Function Real
open scoped NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The AdS time rotation moves a point into its local future -/

section Rotation

/-- The time rotation by `Circle.exp θ`, in coordinates. -/
theorem kRot_exp_apply {d : ℕ} (θ : ℝ) (p : KAmb d) :
    kRot (Circle.exp θ) p =
      (cos θ * p.1 - sin θ * p.2.1, (sin θ * p.1 + cos θ * p.2.1, p.2.2)) := by
  rw [kRot_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem kRot_exp_mem_kModel {a : KAmb 2} (ha : a ∈ kModel (-1) 2) (θ : ℝ) :
    kRot (Circle.exp θ) a ∈ kModel (-1) 2 := by
  have ha' : kForm (-1) a = 1 := ha
  show kForm (-1) _ = 1
  rw [kRot_exp_apply]
  simp only [kForm, Causal.Flat.minkQ] at ha' ⊢
  linear_combination ha' + (a.1 ^ 2 + a.2.1 ^ 2) * sin_sq_add_cos_sq θ

/-- **`a ≪ R_θ a`** in the local relation of `X₋₁`, for `0 < sin θ` and
`(1 − cos θ)(a₀² + a_t²) < 2` (before the first conjugate point). -/
theorem klt_kRot_exp {a : KAmb 2} (ha : a ∈ kModel (-1) 2) {φ ψ : ℝ} (h1 : 0 < sin (ψ - φ))
    (h2 : (1 - cos (ψ - φ)) * (a.1 ^ 2 + a.2.1 ^ 2) < 2) :
    KLt (-1) (kRot (Circle.exp φ) a) (kRot (Circle.exp ψ) a) := by
  rw [klt_neg_one_iff (kRot_exp_mem_kModel ha φ) (kRot_exp_mem_kModel ha ψ)]
  have ha' : kForm (-1) a = 1 := ha
  simp only [kForm, Causal.Flat.minkQ] at ha'
  set S := a.1 ^ 2 + a.2.1 ^ 2 with hS
  have hS1 : 1 ≤ S := by nlinarith [norm_nonneg a.2.2]
  have hP : kPolar (-1) (kRot (Circle.exp φ) a) (kRot (Circle.exp ψ) a) =
      1 - (1 - cos (ψ - φ)) * S := by
    rw [kRot_exp_apply, kRot_exp_apply, cos_sub]
    simp only [kPolar, Causal.Flat.minkB, real_inner_self_eq_norm_sq]
    linear_combination ha'
  have hT : adsTime (kRot (Circle.exp φ) a) (kRot (Circle.exp ψ) a) = sin (ψ - φ) * S := by
    rw [kRot_exp_apply, kRot_exp_apply, sin_sub]
    simp only [adsTime]
    ring
  have hc : cos (ψ - φ) < 1 := by
    rcases (cos_le_one (ψ - φ)).lt_or_eq with h | h
    · exact h
    · have := sin_sq_add_cos_sq (ψ - φ)
      rw [h] at this
      nlinarith
  rw [hP, hT]
  refine ⟨by linarith, ?_, by positivity⟩
  have : 0 < (1 - cos (ψ - φ)) * S := mul_pos (by linarith) (by linarith)
  linarith

/-- **A small angle**: for `a ∈ X₋₁` and `ρ > 0`, an angle `θ` with `0 < sin θ`,
`(1 − cos θ)(a₀² + a_t²) < 2` and `R_{±θ} a` within `ρ` of `a`. -/
theorem exists_small_kRot_angle {a : KAmb 2} (ha : a ∈ kModel (-1) 2) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ θ : ℝ, 0 < sin θ ∧ (1 - cos θ) * (a.1 ^ 2 + a.2.1 ^ 2) < 2 ∧
      dist (kRot (Circle.exp θ) a) a < ρ ∧ dist (kRot (Circle.exp (-θ)) a) a < ρ := by
  have ha' : kForm (-1) a = 1 := ha
  simp only [kForm, Causal.Flat.minkQ] at ha'
  set S := a.1 ^ 2 + a.2.1 ^ 2 with hS
  have hS1 : 1 ≤ S := by nlinarith [norm_nonneg a.2.2]
  have hc : Continuous fun θ : ℝ => kRot (Circle.exp θ) a := by
    simp only [kRot_exp_apply]
    fun_prop
  have h0 : kRot (Circle.exp 0) a = a := by
    rw [kRot_exp_apply]; simp
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.1 hc.continuousAt (ε := ρ) hρ
  set θ := min (δ / 2) (1 / S) with hθ
  have hθ0 : 0 < θ := lt_min (by linarith) (by positivity)
  have hθS : θ * S ≤ 1 := by
    have := min_le_right (δ / 2) (1 / S)
    rw [← hθ] at this
    calc θ * S ≤ 1 / S * S := by gcongr
      _ = 1 := by field_simp
  have hθ1 : θ ≤ 1 := by nlinarith
  have hθδ : θ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨θ, sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_gt_three]), ?_, ?_, ?_⟩
  · have hcos := one_sub_sq_div_two_le_cos (x := θ)
    have : (1 - cos θ) * S ≤ θ ^ 2 / 2 * S := by
      apply mul_le_mul_of_nonneg_right _ (by linarith); linarith
    nlinarith
  · have := hcont (x := θ) (by rw [Real.dist_eq, sub_zero, abs_of_pos hθ0]; exact hθδ)
    rwa [h0] at this
  · have := hcont (x := -θ) (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hθ0]; exact hθδ)
    rwa [h0] at this

/-- **Points of the local future arbitrarily close**: every point `a` of `X₋₁` has, within any
`ρ > 0`, a point `b` with `KLt (−1) a b`. -/
theorem exists_klt_near_right (a : kModel (-1) 2) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ b : kModel (-1) 2, dist b a < ρ ∧ KLt (-1) (a : KAmb 2) b := by
  obtain ⟨θ, h1, h2, hd, -⟩ := exists_small_kRot_angle a.2 hρ
  refine ⟨⟨_, kRot_exp_mem_kModel a.2 θ⟩, hd, ?_⟩
  have h := klt_kRot_exp a.2 (φ := 0) (ψ := θ) (by rwa [sub_zero]) (by rwa [sub_zero])
  have h0 : kRot (Circle.exp 0) (a : KAmb 2) = a := by
    rw [kRot_exp_apply]; simp
  rwa [h0] at h

/-- **Points of the local past arbitrarily close.** -/
theorem exists_klt_near_left (a : kModel (-1) 2) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ b : kModel (-1) 2, dist b a < ρ ∧ KLt (-1) (b : KAmb 2) a := by
  obtain ⟨θ, h1, h2, -, hd⟩ := exists_small_kRot_angle a.2 hρ
  refine ⟨⟨_, kRot_exp_mem_kModel a.2 (-θ)⟩, hd, ?_⟩
  have h := klt_kRot_exp a.2 (φ := -θ) (ψ := 0) (by rwa [zero_sub, neg_neg])
    (by rwa [zero_sub, neg_neg])
  have h0 : kRot (Circle.exp 0) (a : KAmb 2) = a := by
    rw [kRot_exp_apply]; simp
  rwa [h0] at h

end Rotation

namespace SingularChartStructure

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}
  {D : Causal.Causality M} {x : M}

/-! ## 2. Regular points -/

/-- **A regular point is in `Z⁺`** (every singular `(−1)`-structure, every Causality extending its
precausality): in every neighbourhood, the end of a short chord of a chart. -/
theorem mem_Zplus_of_notMem_sing (hD : D.toPrecausality = A.precausality) (hx : x ∉ A.sing) :
    x ∈ D.Zplus := by
  intro U hU
  obtain ⟨e, he, hxe⟩ := A.exists_chart hx
  have hO := e.isOpen_image_source_inter (isOpen_interior (s := U))
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 hO (e x) ⟨x, ⟨hxe, mem_interior_iff_mem_nhds.2 hU⟩,
    rfl⟩
  obtain ⟨ρ, hρ, hch⟩ := hasChords_neg (by norm_num : (-1 : ℝ) < 0) (e x) r₀ hr₀
  obtain ⟨b, hb, hxb⟩ := exists_klt_near_right (e x) hρ
  obtain ⟨c, hc, hc0, hc1, hcd, hcr⟩ := hch _ _ (by rwa [dist_self]) hb hxb
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ e '' (e.source ∩ interior U) := fun s hs => hball (hcd s hs)
  obtain ⟨y, ⟨hye, hyU⟩, hyb⟩ := hin 1 ⟨zero_le_one, le_rfl⟩
  have hj := curveJoin_chord he hxe hye hc hc0 hyb.symm hin hcr
  refine ⟨y, Causal.Precausality.mem_Iplus_singleton.2 ((lt_iff_of_toPrecausality hD ⊤ x y).2
    (Relation.TransGen.single (hj.mono_set fun _ _ => trivial))), interior_subset hyU⟩

/-- **A regular point is in `Z⁻`.** -/
theorem mem_Zminus_of_notMem_sing (hD : D.toPrecausality = A.precausality) (hx : x ∉ A.sing) :
    x ∈ D.Zminus := by
  intro U hU
  obtain ⟨e, he, hxe⟩ := A.exists_chart hx
  have hO := e.isOpen_image_source_inter (isOpen_interior (s := U))
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 hO (e x) ⟨x, ⟨hxe, mem_interior_iff_mem_nhds.2 hU⟩,
    rfl⟩
  obtain ⟨ρ, hρ, hch⟩ := hasChords_neg (by norm_num : (-1 : ℝ) < 0) (e x) r₀ hr₀
  obtain ⟨b, hb, hbx⟩ := exists_klt_near_left (e x) hρ
  obtain ⟨c, hc, hc0, hc1, hcd, hcr⟩ := hch _ _ hb (by rwa [dist_self]) hbx
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ e '' (e.source ∩ interior U) := fun s hs => hball (hcd s hs)
  obtain ⟨y, ⟨hye, hyU⟩, hyb⟩ := hin 0 ⟨le_rfl, zero_le_one⟩
  have hj := curveJoin_chord he hye hxe hc hyb.symm hc1 hin hcr
  refine ⟨y, Causal.Precausality.mem_Iminus_singleton.2 ((lt_iff_of_toPrecausality hD ⊤ y x).2
    (Relation.TransGen.single (hj.mono_set fun _ _ => trivial))), interior_subset hyU⟩

/-! ## 3. Singular points read at a vertex -/

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData}

/-- **A vertex reading with a local future gives `Z⁺`**: if `x` is read at the vertex of
`e(𝔢(L))` and `ℍ⁺(𝔢(L)) ≠ ∅`, every neighbourhood of `x` holds a point of `I⁺(x)` (radial curves of
`futIn_ball_eq_all`). Any link type with a local future. -/
theorem IsSingLinePointVia.mem_Zplus (hD : D.toPrecausality = A.precausality)
    (h : A.IsSingLinePointVia x Δ) (hne : (Δ.hypPart true).Nonempty) : x ∈ D.Zplus := by
  intro U hU
  obtain ⟨φ, hxφ, hO, hφ⟩ := h
  obtain ⟨ε₀, hε₀, -, hF⟩ := A.futIn_ball_eq_all hxφ hO hφ
  have ht : IsOpen (φ.target ∩ φ.symm ⁻¹' interior U) :=
    φ.isOpen_inter_preimage_symm isOpen_interior
  have hxt : φ x ∈ φ.target ∩ φ.symm ⁻¹' interior U :=
    ⟨φ.map_source hxφ, by rw [mem_preimage, φ.left_inv hxφ]; exact mem_interior_iff_mem_nhds.2 hU⟩
  obtain ⟨ε₁, hε₁, hball₁⟩ := Susp.exists_ball_subset_of_isOpen ht hO hxt
  set ε := min ε₀ ε₁ with hε_def
  have hε : 0 < ε := lt_min hε₀ hε₁
  obtain ⟨eF, -⟩ := hF ε hε (min_le_left _ _)
  obtain ⟨σ, hσ⟩ := hne
  set z : Susp (BiSusp L) := Susp.mk (σ, ε / 2)
  have hzc : z ∈ suspCone (Δ.hypPart true) := ⟨(σ, ε / 2), ⟨hσ, half_pos hε⟩, rfl⟩
  have hzb : z ∈ (Susp.ball ε : Set (Susp (BiSusp L))) := by
    show (ε / 2 : ℝ≥0) < ε
    exact half_lt_self hε
  have hzt := hball₁ (Susp.ball_mono (min_le_right _ _) hzb)
  have hy : φ.symm z ∈ A.FutIn (KLt (-1)) (φ.source ∩ φ ⁻¹' Susp.ball ε) x := by
    rw [eF]
    refine ⟨φ.map_target hzt.1, ?_⟩
    rw [mem_preimage, φ.right_inv hzt.1]
    exact ⟨hzc, hzb⟩
  obtain ⟨γ, hγ, -, h0, h1⟩ := hy
  exact ⟨φ.symm z, Causal.Precausality.mem_Iplus_singleton.2 ((lt_iff_of_toPrecausality hD ⊤ _ _).2
    (Relation.TransGen.single ⟨γ, hγ, fun _ _ => trivial, h0, h1⟩)), interior_subset hzt.2⟩

/-- **A vertex reading with a local past gives `Z⁻`.** -/
theorem IsSingLinePointVia.mem_Zminus (hD : D.toPrecausality = A.precausality)
    (h : A.IsSingLinePointVia x Δ) (hne : (Δ.hypPart false).Nonempty) : x ∈ D.Zminus := by
  intro U hU
  obtain ⟨φ, hxφ, hO, hφ⟩ := h
  obtain ⟨ε₀, hε₀, -, hF⟩ := A.futIn_ball_eq_all hxφ hO hφ
  have ht : IsOpen (φ.target ∩ φ.symm ⁻¹' interior U) :=
    φ.isOpen_inter_preimage_symm isOpen_interior
  have hxt : φ x ∈ φ.target ∩ φ.symm ⁻¹' interior U :=
    ⟨φ.map_source hxφ, by rw [mem_preimage, φ.left_inv hxφ]; exact mem_interior_iff_mem_nhds.2 hU⟩
  obtain ⟨ε₁, hε₁, hball₁⟩ := Susp.exists_ball_subset_of_isOpen ht hO hxt
  set ε := min ε₀ ε₁ with hε_def
  have hε : 0 < ε := lt_min hε₀ hε₁
  obtain ⟨-, eP⟩ := hF ε hε (min_le_left _ _)
  obtain ⟨σ, hσ⟩ := hne
  set z : Susp (BiSusp L) := Susp.mk (σ, ε / 2)
  have hzc : z ∈ suspCone (Δ.hypPart false) := ⟨(σ, ε / 2), ⟨hσ, half_pos hε⟩, rfl⟩
  have hzb : z ∈ (Susp.ball ε : Set (Susp (BiSusp L))) := by
    show (ε / 2 : ℝ≥0) < ε
    exact half_lt_self hε
  have hzt := hball₁ (Susp.ball_mono (min_le_right _ _) hzb)
  have hy : φ.symm z ∈ A.PastIn (KLt (-1)) (φ.source ∩ φ ⁻¹' Susp.ball ε) x := by
    rw [eP]
    refine ⟨φ.map_target hzt.1, ?_⟩
    rw [mem_preimage, φ.right_inv hzt.1]
    exact ⟨hzc, hzb⟩
  obtain ⟨γ, hγ, -, h0, h1⟩ := hy
  exact ⟨φ.symm z, Causal.Precausality.mem_Iminus_singleton.2 ((lt_iff_of_toPrecausality hD ⊤ _ _).2
    (Relation.TransGen.single ⟨γ, hγ, fun _ _ => trivial, h0, h1⟩)), interior_subset hzt.2⟩

end SingularChartStructure

/-- **At a time-like `p`, `ℍ⁺(𝔢(L))` and `ℍ⁻(𝔢(L))` are non-empty** (one component each,
`hypPart_count`). -/
theorem GammaLinkCircle.DevData.hypPart_nonempty_of_timelike {L : Type*} [TopologicalSpace L]
    {C : GammaLinkCircle L} (Δ : C.DevData) (hp : Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0)
    (b : Bool) : (Δ.hypPart b).Nonempty := by
  obtain ⟨b', hb'⟩ := GammaLinkCircle.exists_linkType_eq_timelike hp
  obtain ⟨hF, hP⟩ := Δ.hypPart_count (GammaLinkCircle.hasType_iff.2 hb')
  cases b
  · obtain ⟨e⟩ := hP
    obtain ⟨y, -⟩ := ConnectedComponents.surjective_coe (e.symm ⟨0, Nat.one_pos⟩)
    exact ⟨y.1, y.2⟩
  · obtain ⟨e⟩ := hF
    obtain ⟨y, -⟩ := ConnectedComponents.surjective_coe (e.symm ⟨0, Nat.one_pos⟩)
    exact ⟨y.1, y.2⟩

namespace SingularChartStructure

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}
  {D : Causal.Causality M}

/-! ## 4. The statement and the corollary -/

/-- **Chronal neighbours in a particle structure** (`κ = −1`, N20 § 5): every point lies in
`Z⁻ ∩ Z⁺` for every Causality `D` extending `A.precausality`. -/
theorem IsParticleStructure.mem_Zminus_inter_Zplus (hA : A.IsParticleStructure)
    (hD : D.toPrecausality = A.precausality) (x : M) : x ∈ D.Zminus ∩ D.Zplus := by
  by_cases hx : x ∈ A.sing
  · obtain ⟨L, _, C, Δ, h, hp⟩ := hA x hx
    exact ⟨h.mem_Zminus hD (Δ.hypPart_nonempty_of_timelike hp false),
      h.mem_Zplus hD (Δ.hypPart_nonempty_of_timelike hp true)⟩
  · exact ⟨mem_Zminus_of_notMem_sing hD hx, mem_Zplus_of_notMem_sing hD hx⟩

variable {N : Type*} [TopologicalSpace N] {B : SingularKStructure (-1) N}
  {C : Causal.Causality M} {D : Causal.Causality N} {i : M → N} {S : Set M}

/-- **`bbscor:bordgh` for a particle-structure target, `hZ` discharged** (DEC-276 (a)): the
conclusion of `IsCauchyEmbeddingFor.bordgh` with its hypothesis `i '' S ⊆ D.Zminus ∩ D.Zplus`
replaced by `B.IsParticleStructure`. -/
theorem IsCauchyEmbeddingFor.bordgh_of_isParticleStructure [T2Space N] [SecondCountableTopology N]
    (h : A.IsCauchyEmbeddingFor B C D i S) (hB : B.IsParticleStructure) (hD : D.IsCausal)
    (hpush : D.LocallyPushUp) :
    frontier (range i) = bordPlus D (range i) ∪ bordMinus D (range i) ∧
      Disjoint (bordPlus D (range i)) (bordMinus D (range i)) ∧
      IsClosed (bordPlus D (range i)) ∧ IsClosed (bordMinus D (range i)) ∧
      B.IsAchronal (bordPlus D (range i)) ∧ B.IsAchronal (bordMinus D (range i)) ∧
      D.IsAchronal (bordPlus D (range i)) ∧ D.IsAchronal (bordMinus D (range i)) ∧
      B.IsEdgeless (bordPlus D (range i)) ∧ B.IsEdgeless (bordMinus D (range i)) ∧
      D.Iminus ⊤ (bordPlus D (range i)) ∩ D.Iplus ⊤ (bordMinus D (range i)) ⊆ range i ∧
      range i ∩ D.Iminus ⊤ (range i)ᶜ ⊆ D.Iminus ⊤ (bordPlus D (range i)) ∧
      range i ∩ D.Iplus ⊤ (range i)ᶜ ⊆ D.Iplus ⊤ (bordMinus D (range i)) :=
  h.bordgh hD hpush fun y _ => hB.mem_Zminus_inter_Zplus h.2.2.1 y

end SingularChartStructure

/-! ## 5. Instances -/

open SingularChartStructure

/-- **Instance, regular**: in `ũAdS₃` with its § 6 Causality every point is in `Z⁻ ∩ Z⁺`. -/
theorem adsCover_mem_Zminus_inter_Zplus (z : AdSCover 2) :
    z ∈ (adsCoverStructure.adsParticleCausality adsCoverStructure_isParticleStructure).Zminus ∩
      (adsCoverStructure.adsParticleCausality adsCoverStructure_isParticleStructure).Zplus :=
  adsCoverStructure_isParticleStructure.mem_Zminus_inter_Zplus
    (adsCoverStructure.adsParticleCausality_toPrecausality _) z

/-- **Instance, singular**: the elliptic local model `e(𝔢(L))` of cone angle `π`
(`exists_isMassiveParticleStructure`), a particle structure with a non-empty singular set; with its
§ 6 Causality every point, singular ones included, is in `Z⁻ ∩ Z⁺`. -/
theorem exists_singular_mem_Zminus_inter_Zplus :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (hA : (Δ.liftedSusp.kSuspStructure (-1)).IsParticleStructure),
      (Δ.liftedSusp.kSuspStructure (-1)).sing.Nonempty ∧
      ∀ x, x ∈ ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).Zminus ∩
        ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).Zplus := by
  obtain ⟨L, _, C, Δ, -, h⟩ := exists_isMassiveParticleStructure
  obtain ⟨hA, hne⟩ := h (-1)
  exact ⟨L, inferInstance, C, Δ, hA.isParticleStructure, hne, fun x =>
    hA.isParticleStructure.mem_Zminus_inter_Zplus
      (adsParticleCausality_toPrecausality _ _) x⟩

end GX
