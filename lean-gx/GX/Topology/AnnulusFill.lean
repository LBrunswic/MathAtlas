import GX.Topology.EndsFrontier

/-!
# An annulus with one end at a point is a disc once the point is added

Target `T-bbs-annulus-fill` (`roadmap/roadmap.toml`; research, `papers/bbs/NOTES-3+1.md`
N63 § 1), part (1): point-set topology only, no import from `GX.BBS` or `GX.Lorentz`. **No label is
marked.** `papers/bbs/legacy/labeled/colI_v1.tex`, l.2185 and l.2221, uses the fact for a de Sitter
region:

> a disk with an extreme BTZ-like singularity removed. (l.2185)
>
> Hence, the closure of each de Sitter component is a closed disk. (l.2221)

## Main declarations (all proved, 0 `sorry`)

Names in `GX.AnnulusFill`; `annulusEnd e b` is the limit set in `X` of the end `b` of
`e : U ≃ₜ Circle × ℝ` (`GX.EndsFrontier.annulusEnd`).
* **(1)** `nonempty_plane_of_annulusEnd`: `X` Hausdorff, `closure U` compact, `x ∉ U`, one end of `e` is
  `{x}`, the other does not contain `x`; then `insert x U ≃ₜ ℝ²`. `U` need not be open.
* **The two hypotheses on the ends are necessary.** `nonempty_plane_iff`: for `U` open they are
  equivalent to `insert x U ≃ₜ ℝ²`. `onePoint_not_plane`: the second one fails, and the conclusion with
  it, for `Circle × ℝ` in its one-point compactification, both ends of which are `{∞}`
  (`GX.EndsFrontier.onePoint_ends_equal`).
* **When `insert x U` is open** (`nonempty_plane_of_isOpen_insert`; `U` open, `x ∈ closure U`): it is
  enough that `x` is not in both ends.
* **The converse construction.** `nonempty_annulus_of_plane`: if `x ∉ U` and `insert x U ≃ₜ ℝ²`, then
  `U ≃ₜ Circle × ℝ`.
* **Both ends at a point.** `nonempty_sphere_of_annulusEnd`: `U` open, ends `{x}` and `{y}`, `x ≠ y`;
  then `closure U = insert y (insert x U)`, homeomorphic to the unit sphere of `ℝ³`.
* **The filling is unique.** `IsGermEnd e b x`: `x ∉ U` and the neighbourhoods of `x` have the same traces
  on `U` as the end `b` of `Y × ℝ`. `fillHomeomorph`: two fillings of one end of `Y × ℝ`, in `T₁`
  spaces, are homeomorphic. `isGermEnd_of_annulusEnd`: the hypotheses of (1) give `IsGermEnd`, for `Y`
  compact. `isGermEnd_punctChart`: the model, `ℂ ∖ {0}` with `w ↦ (w / |w|, ∓ log |w|)`, at `0`.
* **Instance** `onePoint_complex_ends`: `ℂ ∖ {0}` in the one-point compactification of `ℂ`, with ends
  `{0}` and `{∞}`: the hypotheses of (1) and of the sphere statement hold together.

## Hypothesis checklist

| roadmap | here |
|---|---|
| « X Hausdorff » | ✓ carried |
| « U ⊆ X with compact closure » | ✓ carried; `U` open is not assumed in (1), it is in `nonempty_plane_iff`, `nonempty_plane_of_isOpen_insert` and the sphere statement |
| « e : U ≃ₜ Circle × ℝ, x ∉ U » | ✓ carried |
| « annulusEnd e b = {x} » | ✓ carried; necessary for `U` open (`nonempty_plane_iff`) |
| « x ∉ annulusEnd e (!b) » | ✓ carried; necessary for `U` open (`nonempty_plane_iff`), and `onePoint_not_plane` |

Instances of all the hypotheses: `onePoint_complex_ends`; on a singular HS-surface,
`GX.BBS.HSAnnulusFill`.

## SCOPE (disclosed)

* **(a)** « closed disk » (l.2221) is not claimed: the homeomorphism type of the closure at the other
  end is not determined, only `insert x U`.
* **(b)** That the hypothesis « `closure U` compact » is necessary is not claimed.
* **(c)** If both ends are the same point, `closure U` is not described; `onePoint_not_plane` is the
  example.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`;
`OnePoint.equivOfIsEmbeddingOfRangeEq`, `onePointEquivSphereOfFinrankEq`; `GX.Topology.EndsFrontier`.
-/

open Set Filter Topology

namespace GX.AnnulusFill

open GX.EndsFrontier

/-! ## 1. An end that converges to a point, and the uniqueness of the filling -/

section Fill

variable {X X' Y : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
  {U : Set X} {U' : Set X'} {x : X} {x' : X'}

/-- **The end `b` of `e : U ≃ₜ Y × ℝ` is the germ of `U` at `x`**: `x ∉ U`, each neighbourhood of `x`
contains `e⁻¹ {n < ±t}` for some `n`, and each `e⁻¹ {n < ±t}` contains the trace on `U` of a
neighbourhood of `x`. -/
structure IsGermEnd (e : U ≃ₜ Y × ℝ) (b : Bool) (x : X) : Prop where
  notMem : x ∉ U
  tendsto : ∀ W ∈ 𝓝 x, ∃ n, ∀ p ∈ endNhd Y b n, (e.symm p : X) ∈ W
  nhds : ∀ n, ∃ W ∈ 𝓝 x, ∀ u : U, (u : X) ∈ W → e u ∈ endNhd Y b n

open scoped Classical in
/-- The map `insert x U → insert x' U'` equal to `e'⁻¹ ∘ e` on `U`, with `x ↦ x'`. -/
noncomputable def fillFun (e : U ≃ₜ Y × ℝ) (e' : U' ≃ₜ Y × ℝ) (x : X) (x' : X')
    (y : (insert x U : Set X)) : (insert x' U' : Set X') :=
  if h : (y : X) = x then ⟨x', mem_insert _ _⟩
  else ⟨e'.symm (e ⟨y, y.2.resolve_left h⟩), Or.inr (Subtype.prop _)⟩

theorem fillFun_self (e : U ≃ₜ Y × ℝ) (e' : U' ≃ₜ Y × ℝ) :
    fillFun e e' x x' ⟨x, mem_insert _ _⟩ = ⟨x', mem_insert _ _⟩ := dif_pos rfl

theorem fillFun_of_mem (hx : x ∉ U) (e : U ≃ₜ Y × ℝ) (e' : U' ≃ₜ Y × ℝ) (u : U) :
    fillFun e e' x x' ⟨u, Or.inr u.2⟩ = ⟨e'.symm (e u), Or.inr (Subtype.prop _)⟩ :=
  dif_neg fun h : (u : X) = x => hx (h ▸ u.2)

theorem fillFun_fillFun {e : U ≃ₜ Y × ℝ} {e' : U' ≃ₜ Y × ℝ} (hx : x ∉ U) (hx' : x' ∉ U')
    (y : (insert x U : Set X)) : fillFun e' e x' x (fillFun e e' x x' y) = y := by
  obtain ⟨y, rfl | hy⟩ := y
  · rw [fillFun_self, fillFun_self]
  · rw [fillFun_of_mem hx e e' ⟨y, hy⟩, fillFun_of_mem hx' e' e]
    simp

theorem continuous_fillFun [T1Space X] {e : U ≃ₜ Y × ℝ} {e' : U' ≃ₜ Y × ℝ} {b : Bool}
    (h : IsGermEnd e b x) (h' : IsGermEnd e' b x') : Continuous (fillFun e e' x x') := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  obtain ⟨y, hy⟩ := y
  by_cases hyx : y = x
  · subst hyx
    rw [ContinuousAt, fillFun_self, tendsto_subtype_rng]
    intro W hW
    obtain ⟨n, hn⟩ := h'.tendsto W hW
    obtain ⟨V, hV, hVn⟩ := h.nhds n
    refine mem_map.2 (mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hV) ?_)
    rintro ⟨z, rfl | hz⟩ hzV
    · rw [mem_preimage, fillFun_self]; exact mem_of_mem_nhds hW
    · rw [mem_preimage, fillFun_of_mem h.notMem e e' ⟨z, hz⟩]
      exact hn _ (hVn ⟨z, hz⟩ hzV)
  · have hyU := hy.resolve_left hyx
    have hj : IsOpenEmbedding (inclusion (subset_insert x U)) := by
      refine ⟨IsEmbedding.inclusion _, ?_⟩
      have : range (inclusion (subset_insert x U)) = Subtype.val ⁻¹' ({x}ᶜ : Set X) := by
        rw [range_inclusion]
        ext ⟨z, hz⟩
        exact ⟨fun hzU (h1 : z = x) => h.notMem (h1 ▸ hzU), fun h1 => hz.resolve_left h1⟩
      rw [this]
      exact isOpen_compl_singleton.preimage continuous_subtype_val
    refine (hj.continuousAt_iff (x := ⟨y, hyU⟩)).1 (Continuous.continuousAt ?_)
    have : fillFun e e' x x' ∘ inclusion (subset_insert x U) =
        fun u => ⟨e'.symm (e u), Or.inr (Subtype.prop _)⟩ :=
      funext fun u => fillFun_of_mem h.notMem e e' u
    rw [this]
    exact (continuous_subtype_val.comp (e'.symm.continuous.comp e.continuous)).subtype_mk _

/-- **The filling of an end is unique**: if the end `b` of `U ≃ₜ Y × ℝ` is the germ of `U` at `x`,
and the end `b` of `U' ≃ₜ Y × ℝ` that of `U'` at `x'`, then `U ∪ {x} ≃ₜ U' ∪ {x'}`, in `T₁` spaces. -/
noncomputable def fillHomeomorph [T1Space X] [T1Space X'] {e : U ≃ₜ Y × ℝ} {e' : U' ≃ₜ Y × ℝ}
    {b : Bool} (h : IsGermEnd e b x) (h' : IsGermEnd e' b x') :
    (insert x U : Set X) ≃ₜ (insert x' U' : Set X') where
  toFun := fillFun e e' x x'
  invFun := fillFun e' e x' x
  left_inv := fillFun_fillFun h.notMem h'.notMem
  right_inv := fillFun_fillFun h'.notMem h.notMem
  continuous_toFun := continuous_fillFun h h'
  continuous_invFun := continuous_fillFun h' h

/-- **An end with limit set `{x}` is the germ of `U` at `x`**, if `closure U` is compact, `Y` is
compact and the other end does not reach `x`. `U` need not be open. -/
theorem isGermEnd_of_annulusEnd [T2Space X] [CompactSpace Y] (hc : IsCompact (closure U))
    (hxU : x ∉ U) (e : U ≃ₜ Y × ℝ) {b : Bool} (h1 : annulusEnd e b = {x})
    (h2 : x ∉ annulusEnd e (!b)) : IsGermEnd e b x where
  notMem := hxU
  tendsto W hW := by
    have hK : ∀ n, IsCompact (closure ((fun y => (e.symm y : X)) '' endNhd Y b n)) := fun n =>
      hc.of_isClosed_subset isClosed_closure (closure_mono (image_subset e _))
    have hd : Directed (· ⊇ ·) fun n => closure ((fun y => (e.symm y : X)) '' endNhd Y b n) :=
      directed_of_isDirected_le fun m n h => closure_mono (image_mono (antitone_endNhd b h))
    obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact hd hK (U := W) fun z hz => by
      have : z ∈ annulusEnd e b := hz
      rw [h1] at this
      rw [mem_singleton_iff.1 this]; exact hW
    exact ⟨n, fun p hp => hn (subset_closure ⟨p, hp, rfl⟩)⟩
  nhds n := by
    obtain ⟨m, hm⟩ : ∃ m, x ∉ closure ((fun y => (e.symm y : X)) '' endNhd Y (!b) m) := by
      by_contra hcon
      push Not at hcon
      exact h2 (mem_iInter.2 hcon)
    have hco : IsCompact (endNhd Y b (max m n) ∪ endNhd Y (!b) (max m n))ᶜ := by
      cases b
      · rw [Bool.not_false, union_comm]; exact isCompact_compl_endNhd _
      · exact isCompact_compl_endNhd _
    have hcl := (hco.image (continuous_param e)).isClosed
    refine ⟨_, inter_mem (isClosed_closure.isOpen_compl.mem_nhds hm)
      (hcl.isOpen_compl.mem_nhds fun hx => hxU (image_subset e _ hx)), fun u hu => ?_⟩
    have hu1 : e u ∈ endNhd Y b (max m n) ∪ endNhd Y (!b) (max m n) := by
      by_contra hcon
      exact hu.2 ⟨e u, hcon, by simp⟩
    rcases hu1 with hu1 | hu1
    · exact antitone_endNhd b (le_max_right _ _) hu1
    · exact (hu.1 (subset_closure ⟨e u, antitone_endNhd _ (le_max_left _ _) hu1, by simp⟩)).elim

end Fill

/-! ## 2. The model: the punctured plane -/

section Model

theorem sgn_mul_neg (b : Bool) (r : ℝ) : sgn b * (-sgn b * r) = -r := by
  rw [← mul_assoc, mul_neg, sgn_mul_self, neg_one_mul]

/-- **The punctured plane is an annulus**: `w ↦ (w / |w|, ∓ log |w|)`, whose end `b` is at `0`. -/
noncomputable def punctChart (b : Bool) : ({0}ᶜ : Set ℂ) ≃ₜ Circle × ℝ where
  toFun w := (⟨(w : ℂ) / ‖(w : ℂ)‖, mem_sphere_zero_iff_norm.2 (by
    have : (w : ℂ) ≠ 0 := w.2
    simp [this])⟩, -sgn b * Real.log ‖(w : ℂ)‖)
  invFun p := ⟨(Real.exp (-sgn b * p.2) : ℂ) * p.1, by simp⟩
  left_inv w := by
    have hw : ‖(w : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 w.2
    have h1 : -sgn b * (-sgn b * Real.log ‖(w : ℂ)‖) = Real.log ‖(w : ℂ)‖ := by
      rw [← mul_assoc, neg_mul_neg, sgn_mul_self, one_mul]
    refine Subtype.ext ?_
    show (Real.exp (-sgn b * (-sgn b * Real.log ‖(w : ℂ)‖)) : ℂ) * ((w : ℂ) / ‖(w : ℂ)‖) = w
    rw [h1, Real.exp_log (norm_pos_iff.2 w.2)]
    field_simp [Complex.ofReal_ne_zero.2 hw]
  right_inv p := by
    have h0 : ‖(Real.exp (-sgn b * p.2) : ℂ) * p.1‖ = Real.exp (-sgn b * p.2) := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    refine Prod.ext (Subtype.ext ?_) ?_
    · show (Real.exp (-sgn b * p.2) : ℂ) * p.1 / ‖(Real.exp (-sgn b * p.2) : ℂ) * p.1‖ = p.1
      rw [h0, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')]
    · show -sgn b * Real.log ‖(Real.exp (-sgn b * p.2) : ℂ) * p.1‖ = p.2
      rw [h0, Real.log_exp, ← mul_assoc, neg_mul_neg, sgn_mul_self, one_mul]
  continuous_toFun := by
    have hn : ∀ w : ({0}ᶜ : Set ℂ), ‖(w : ℂ)‖ ≠ 0 := fun w => norm_ne_zero_iff.2 w.2
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_
    · exact continuous_subtype_val.div (by fun_prop) fun w => Complex.ofReal_ne_zero.2 (hn w)
    · exact continuous_const.mul ((continuous_norm.comp continuous_subtype_val).log hn)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

theorem isGermEnd_punctChart (b : Bool) : IsGermEnd (punctChart b) b (0 : ℂ) where
  notMem h := h rfl
  tendsto W hW := by
    obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 hW
    obtain ⟨n, hn⟩ := exists_nat_gt (-Real.log ε)
    refine ⟨n, fun p hp => hεW (mem_ball_zero_iff.2 ?_)⟩
    have hp' : (n : ℝ) < sgn b * p.2 := hp
    show ‖(Real.exp (-sgn b * p.2) : ℂ) * p.1‖ < ε
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp,
      ← Real.lt_log_iff_exp_lt hε]
    linarith
  nhds n := by
    refine ⟨_, Metric.ball_mem_nhds 0 (Real.exp_pos (-n)), fun u hu => ?_⟩
    show (n : ℝ) < sgn b * (-sgn b * Real.log ‖(u : ℂ)‖)
    have h1 := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 u.2)).2 (mem_ball_zero_iff.1 hu)
    rw [sgn_mul_neg]; linarith

/-- `ℂ ≃ₜ ℝ²`. -/
noncomputable def complexPlane : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph

end Model

/-! ## 3. An annulus with one end at a point, filled, is a disc -/

section Plane

variable {X : Type*} [TopologicalSpace X] {U : Set X} {x y : X}

theorem nonempty_plane_of_isGermEnd [T1Space X] {e : U ≃ₜ Circle × ℝ} {b : Bool}
    (h : IsGermEnd e b x) : Nonempty ((insert x U : Set X) ≃ₜ EuclideanSpace ℝ (Fin 2)) :=
  ⟨(((fillHomeomorph h (isGermEnd_punctChart b)).trans
    (Homeomorph.setCongr (t := univ) (by
      ext z; by_cases hz : z = 0 <;> simp [hz]))).trans (Homeomorph.Set.univ ℂ)).trans
        complexPlane⟩

/-- **(1) An annulus with one end at a point is a disc once the point is added.** -/
theorem nonempty_plane_of_annulusEnd [T2Space X] (hc : IsCompact (closure U)) (hxU : x ∉ U)
    (e : U ≃ₜ Circle × ℝ) {b : Bool} (h1 : annulusEnd e b = {x}) (h2 : x ∉ annulusEnd e (!b)) :
    Nonempty ((insert x U : Set X) ≃ₜ EuclideanSpace ℝ (Fin 2)) :=
  nonempty_plane_of_isGermEnd (isGermEnd_of_annulusEnd hc hxU e h1 h2)

/-- An end that has `x` as an isolated point is `{x}`. -/
theorem annulusEnd_eq_singleton [T2Space X] (hU : IsOpen U) (hc : IsCompact (closure U))
    (e : U ≃ₜ Circle × ℝ) {b : Bool} (hx : x ∈ annulusEnd e b) {W : Set X} (hW : IsOpen W)
    (hxW : x ∈ W) (hWU : W ∩ frontier U ⊆ {x}) : annulusEnd e b = {x} := by
  have hf : annulusEnd e b ⊆ frontier U := by
    rw [frontier_eq_union_annulusEnd hU e]
    cases b
    · exact subset_union_right
    · exact subset_union_left
  refine subset_antisymm (fun z hz => ?_) (singleton_subset_iff.2 hx)
  by_contra hzx
  obtain ⟨w, hw, hwW, hwx⟩ := (isConnected_annulusEnd hc e b).isPreconnected W {x}ᶜ hW
    isOpen_compl_singleton (fun w _ => by
      by_cases h : w = x
      · exact Or.inl (h ▸ hxW)
      · exact Or.inr h) ⟨x, hx, hxW⟩ ⟨z, hz, hzx⟩
  exact hwx (hWU ⟨hwW, hf hw⟩)

/-- **(1), where `U ∪ {x}` is open**: then the end that reaches `x` is `{x}`, and the hypothesis left
is that the two ends do not both reach `x`. -/
theorem nonempty_plane_of_isOpen_insert [T2Space X] (hU : IsOpen U) (hc : IsCompact (closure U))
    (hxU : x ∉ U) (hx : x ∈ closure U) (ho : IsOpen (insert x U)) (e : U ≃ₜ Circle × ℝ)
    (h : ¬ (x ∈ annulusEnd e true ∧ x ∈ annulusEnd e false)) :
    Nonempty ((insert x U : Set X) ≃ₜ EuclideanSpace ℝ (Fin 2)) := by
  have hW : insert x U ∩ frontier U ⊆ {x} := by
    rw [hU.frontier_eq]
    rintro z ⟨hz | hz, hz'⟩
    · exact hz
    · exact (hz'.2 hz).elim
  have hxf : x ∈ annulusEnd e true ∪ annulusEnd e false := by
    rw [← frontier_eq_union_annulusEnd hU e, hU.frontier_eq]; exact ⟨hx, hxU⟩
  rcases hxf with hb | hb
  · exact nonempty_plane_of_annulusEnd hc hxU e
      (annulusEnd_eq_singleton hU hc e hb ho (mem_insert _ _) hW) fun h' => h ⟨hb, h'⟩
  · exact nonempty_plane_of_annulusEnd hc hxU e
      (annulusEnd_eq_singleton hU hc e hb ho (mem_insert _ _) hW) fun h' => h ⟨h', hb⟩

/-- **The two hypotheses on the ends are necessary**: for `U` open with compact closure in a
Hausdorff space, `e : U ≃ₜ Circle × ℝ` and `x ∉ U`, the set `U ∪ {x}` is homeomorphic to `ℝ²` if
and only if one end of `e` is `{x}` and the other does not contain `x`. -/
theorem nonempty_plane_iff [T2Space X] (hU : IsOpen U) (hc : IsCompact (closure U)) (hxU : x ∉ U)
    (e : U ≃ₜ Circle × ℝ) :
    Nonempty ((insert x U : Set X) ≃ₜ EuclideanSpace ℝ (Fin 2)) ↔
      ∃ b, annulusEnd e b = {x} ∧ x ∉ annulusEnd e (!b) := by
  refine ⟨fun ⟨g⟩ => ?_, fun ⟨b, h1, h2⟩ => nonempty_plane_of_annulusEnd hc hxU e h1 h2⟩
  set S : Set X := insert x U with hS
  let x₀ : S := ⟨x, mem_insert _ _⟩
  have hne : (e.symm (1, 0) : X) ≠ x := fun h => hxU (h ▸ (e.symm (1, 0)).2)
  haveI : ConnectedSpace S := g.symm.surjective.connectedSpace g.symm.continuous
  haveI : LocallyCompactSpace S := g.isOpenEmbedding.locallyCompactSpace
  -- `x` is in the closure of `U`
  have hx : x ∈ closure U := by
    by_contra hx
    have ho : IsOpen ({x₀} : Set S) := by
      have : ({x₀} : Set S) = Subtype.val ⁻¹' (closure U)ᶜ := by
        ext ⟨z, hz⟩
        constructor
        · intro h
          rw [mem_singleton_iff.1 h]; exact hx
        · intro h
          exact Subtype.ext (hz.resolve_right fun h' => h (subset_closure h'))
      rw [this]
      exact isClosed_closure.isOpen_compl.preimage continuous_subtype_val
    have hu := IsClopen.eq_univ ⟨isClosed_singleton, ho⟩ (singleton_nonempty x₀)
    have : (⟨e.symm (1, 0), Or.inr (Subtype.prop _)⟩ : S) ∈ ({x₀} : Set S) := hu ▸ mem_univ _
    exact hne (congrArg Subtype.val this)
  -- near `x` the closure of `U` is in `U ∪ {x}`
  obtain ⟨W, hWo, hxW, hW⟩ : ∃ W, IsOpen W ∧ x ∈ W ∧ W ∩ frontier U ⊆ {x} := by
    obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x₀
    obtain ⟨V, hV, hVK⟩ := mem_nhds_subtype _ _ _ |>.1 hKx
    obtain ⟨W, hWV, hWo, hxW⟩ := mem_nhds_iff.1 hV
    refine ⟨W, hWo, hxW, fun z hz => ?_⟩
    have hz1 : z ∈ closure (W ∩ U) := hWo.inter_closure ⟨hz.1, hz.2.1⟩
    have hsub : W ∩ U ⊆ Subtype.val '' K := fun w hw =>
      ⟨⟨w, Or.inr hw.2⟩, hVK (hWV hw.1), rfl⟩
    obtain ⟨⟨w, hw⟩, -, rfl⟩ :=
      closure_minimal hsub (hK.image continuous_subtype_val).isClosed hz1
    have hz2 := hz.2
    rw [hU.frontier_eq] at hz2
    exact hw.resolve_right hz2.2
  have hf := frontier_eq_union_annulusEnd hU e
  have hxf : x ∈ annulusEnd e true ∪ annulusEnd e false := by
    rw [← hf, hU.frontier_eq]; exact ⟨hx, hxU⟩
  -- the two ends do not both reach `x`: `U ∪ {x}` would be compact
  have hno : ¬ (x ∈ annulusEnd e true ∧ x ∈ annulusEnd e false) := by
    rintro ⟨h1, h2⟩
    rw [annulusEnd_eq_singleton hU hc e h1 hWo hxW hW,
      annulusEnd_eq_singleton hU hc e h2 hWo hxW hW, union_self] at hf
    have : closure U = S := by rw [closure_eq_self_union_frontier, hf, union_singleton]
    haveI : CompactSpace S := isCompact_iff_compactSpace.1 (this ▸ hc)
    haveI := g.compactSpace
    exact (not_compactSpace_iff.2 inferInstance : ¬ CompactSpace (EuclideanSpace ℝ (Fin 2)))
      inferInstance
  rcases hxf with h | h
  · exact ⟨true, annulusEnd_eq_singleton hU hc e h hWo hxW hW, fun h' => hno ⟨h, h'⟩⟩
  · exact ⟨false, annulusEnd_eq_singleton hU hc e h hWo hxW hW, fun h' => hno ⟨h', h⟩⟩

/-- **The converse construction**: a disc with a point removed is an annulus. If `x ∉ U` and
`U ∪ {x} ≃ₜ ℝ²`, then `U ≃ₜ Circle × ℝ`. No separation or compactness is used. -/
theorem nonempty_annulus_of_plane (hxU : x ∉ U)
    (h : Nonempty ((insert x U : Set X) ≃ₜ EuclideanSpace ℝ (Fin 2))) :
    Nonempty (U ≃ₜ Circle × ℝ) := by
  obtain ⟨g⟩ := h
  let g' : (insert x U : Set X) ≃ₜ ℂ := g.trans complexPlane.symm
  let x₀ : (insert x U : Set X) := ⟨x, mem_insert _ _⟩
  let k : (insert x U : Set X) ≃ₜ ℂ := g'.trans (Homeomorph.addRight (-g' x₀))
  have hk : ∀ z, k z = 0 ↔ z = x₀ := fun z => by
    show g' z + -g' x₀ = 0 ↔ _
    rw [← sub_eq_add_neg, sub_eq_zero, g'.injective.eq_iff]
  have hr : range (inclusion (subset_insert x U)) = {x₀}ᶜ := by
    rw [range_inclusion]
    ext ⟨z, hz⟩
    constructor
    · rintro (h1 : z ∈ U) h2
      have h3 : z = x := congrArg Subtype.val h2
      exact hxU (h3 ▸ h1)
    · exact fun h1 => hz.resolve_left fun h2 => h1 (Subtype.ext h2)
  exact ⟨(((IsEmbedding.inclusion (subset_insert x U)).toHomeomorph.trans
    (Homeomorph.setCongr hr)).trans (k.subtype (p := fun z => z ∈ ({x₀}ᶜ : Set _))
      (q := fun w => w ∈ ({0}ᶜ : Set ℂ)) fun z => (hk z).not.symm)).trans (punctChart true)⟩

/-- **Both ends at a point**: `U` open with compact closure in a Hausdorff space, the two ends of
`U ≃ₜ Circle × ℝ` being `{x}` and `{y}`, `x ≠ y`: `closure U = U ∪ {x, y}` is homeomorphic to the
sphere `𝕊²`. -/
theorem nonempty_sphere_of_annulusEnd [T2Space X] (hU : IsOpen U) (hc : IsCompact (closure U))
    (e : U ≃ₜ Circle × ℝ) {b : Bool} (h1 : annulusEnd e b = {x}) (h2 : annulusEnd e (!b) = {y})
    (hxy : x ≠ y) : closure U = insert y (insert x U) ∧
      Nonempty (closure U ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hf : frontier U = {x, y} := by
    rw [frontier_eq_union_annulusEnd hU e]
    cases b
    · rw [h1, show annulusEnd e true = {y} from h2, union_comm]; rfl
    · rw [h1, show annulusEnd e false = {y} from h2]; rfl
  have hcl : closure U = insert y (insert x U) := by
    rw [closure_eq_self_union_frontier, hf]
    ext z; simp only [mem_union, mem_insert_iff, mem_singleton_iff]; tauto
  have hnot : ∀ z ∈ frontier U, z ∉ U := fun z hz => by
    rw [hU.frontier_eq] at hz; exact hz.2
  have hxU : x ∉ U := hnot x (hf ▸ Or.inl rfl)
  have hyU : y ∉ U := hnot y (hf ▸ Or.inr rfl)
  obtain ⟨g⟩ := nonempty_plane_of_annulusEnd hc hxU e h1 (by rw [h2]; exact hxy)
  refine ⟨hcl, ?_⟩
  have hsub : insert x U ⊆ closure U := hcl ▸ subset_insert _ _
  haveI : CompactSpace (closure U) := isCompact_iff_compactSpace.1 hc
  have hr : range (inclusion hsub) = {⟨y, hcl ▸ mem_insert _ _⟩}ᶜ := by
    rw [range_inclusion]
    ext ⟨z, hz⟩
    rw [hcl] at hz
    constructor
    · rintro hz1 hz2
      have hzy : z = y := congrArg Subtype.val hz2
      rcases (show z ∈ insert x U from hz1) with h | h
      · exact hxy (h.symm.trans hzy)
      · exact hyU (hzy ▸ h)
    · exact fun h => hz.resolve_left fun h' => h (Subtype.ext h')
  have k := OnePoint.equivOfIsEmbeddingOfRangeEq _ _ (IsEmbedding.inclusion hsub) hr
  exact ⟨(k.symm.trans g.onePointCongr).trans
    (onePointEquivSphereOfFinrankEq (ι := Fin 3) (by simp))⟩

end Plane

/-! ## 4. Instances -/

section Examples

/-- **The second hypothesis fails and so does the conclusion**: in the one-point compactification of
`Circle × ℝ`, for every parametrisation of the open annulus `Circle × ℝ` its two ends are `{∞}`,
and `U ∪ {∞}` is not homeomorphic to `ℝ²`. -/
theorem onePoint_not_plane :
    let U : Set (OnePoint (Circle × ℝ)) := range OnePoint.some
    IsOpen U ∧ IsCompact (closure U) ∧ OnePoint.infty ∉ U ∧ Nonempty (U ≃ₜ Circle × ℝ) ∧
      (∀ (e : U ≃ₜ Circle × ℝ) (b : Bool), annulusEnd e b = {OnePoint.infty}) ∧
      ¬ Nonempty ((insert OnePoint.infty U : Set (OnePoint (Circle × ℝ))) ≃ₜ
        EuclideanSpace ℝ (Fin 2)) := by
  intro U
  obtain ⟨hU, hN, -, hE⟩ := onePoint_ends_equal
  have hE' : ∀ (e : U ≃ₜ Circle × ℝ) (b : Bool), annulusEnd e b = {OnePoint.infty} := by
    intro e b
    have : annulusEnd e b ∈ annulusEnds U := ⟨e, b, rfl⟩
    rw [hE] at this
    simpa using this
  have hi : OnePoint.infty ∉ U := OnePoint.infty_notMem_range_coe
  have hc : IsCompact (closure U) := isClosed_closure.isCompact
  refine ⟨hU, hc, hi, hN, hE', fun h => ?_⟩
  obtain ⟨b, -, h2⟩ := (nonempty_plane_iff hU hc hi hN.some).1 h
  exact h2 (by rw [hE']; rfl)

/-- **Instance**: in the one-point compactification of `ℂ`, `U = ℂ ∖ {0}` satisfies every hypothesis of
`nonempty_plane_of_annulusEnd` at `x = 0` and of `nonempty_sphere_of_annulusEnd` at `x = 0`,
`y = ∞`. -/
theorem onePoint_complex_ends :
    ∃ (U : Set (OnePoint ℂ)) (e : U ≃ₜ Circle × ℝ) (b : Bool), IsOpen U ∧ IsCompact (closure U) ∧
      ((0 : ℂ) : OnePoint ℂ) ∉ U ∧ annulusEnd e b = {((0 : ℂ) : OnePoint ℂ)} ∧
      ((0 : ℂ) : OnePoint ℂ) ∉ annulusEnd e (!b) ∧ annulusEnd e (!b) = {OnePoint.infty} := by
  have hj : IsOpenEmbedding ((↑) : ℂ → OnePoint ℂ) := OnePoint.isOpenEmbedding_coe
  set U : Set (OnePoint ℂ) := (↑) '' ({0}ᶜ : Set ℂ) with hUdef
  have hU : IsOpen U := hj.isOpenMap _ isOpen_compl_singleton
  have hc : IsCompact (closure U) := isClosed_closure.isCompact
  have h0 : ((0 : ℂ) : OnePoint ℂ) ∉ U := by
    rintro ⟨w, hw, h⟩; exact hw (OnePoint.coe_injective h)
  let e : U ≃ₜ Circle × ℝ := (hj.isEmbedding.homeomorphImage _).symm.trans (punctChart true)
  have hins : insert ((0 : ℂ) : OnePoint ℂ) U = range ((↑) : ℂ → OnePoint ℂ) := by
    rw [hUdef, ← image_insert_eq, ← image_univ]
    congr 1
    ext z; by_cases hz : z = 0 <;> simp [hz]
  obtain ⟨b, h1, h2⟩ := (nonempty_plane_iff hU hc h0 e).1
    ⟨((Homeomorph.setCongr hins).trans hj.isEmbedding.toHomeomorph.symm).trans complexPlane⟩
  have hf : frontier U ⊆ {((0 : ℂ) : OnePoint ℂ), OnePoint.infty} := by
    rw [hU.frontier_eq]
    rintro z ⟨-, hz⟩
    by_cases hzi : z = OnePoint.infty
    · exact Or.inr hzi
    · obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hzi
      by_cases hw : w = 0
      · exact Or.inl (by rw [hw])
      · exact (hz ⟨w, hw, rfl⟩).elim
  have hE : annulusEnd e (!b) ⊆ frontier U := by
    rw [frontier_eq_union_annulusEnd hU e]
    cases b
    · exact subset_union_left
    · exact subset_union_right
  refine ⟨U, e, b, hU, hc, h0, h1, h2, ?_⟩
  refine ((isConnected_annulusEnd hc e (!b)).nonempty.subset_singleton_iff).1 fun z hz => ?_
  exact (hf (hE hz)).resolve_left fun h => h2 (h ▸ hz)

end Examples

end GX.AnnulusFill
