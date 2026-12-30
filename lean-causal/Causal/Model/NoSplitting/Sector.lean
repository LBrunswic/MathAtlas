import Causal.Retract
import Causal.CauchyLevels
import Causal.Model.StaticCauchy
import Causal.Model.MeasuresEAlpha

/-!
# The time-like line which opens into a sector

The model of target `T-abs-no-splitting`; it is the only file of the target which uses one. No label of ETT is certified by this file.

`Sector = {(t, x) ∈ ℝ² : |x| ≤ max(t, 0)/2}`: the half-line `{x = 0}` for `t ≤ 0`, a sector for `t ≥ 0`. The relation `x ≤_U y` is given by
the graphs in `U` of the 1-Lipschitz maps, and `x ≪_U y` by those of the `k`-Lipschitz ones, `k < 1` (`le_iff_exists`, `lt_iff_exists`): the
static relations of `ℝ × ℝ`, for the curves drawn in `Sector`.

**The idea.** The map `ret (t, x) = (t, x cut to [-max(t,0)/2, max(t,0)/2])` retracts `ℝ²` on `Sector`. The edges have speed `1/2 < 1`, so it
sends a graph to a graph, with constant `max(L, 1/2)` (`isRetraction`). Hence all the properties are those of `ℝ²`
(`Causal.Retract`): at the tip nothing has to be checked. The admissible measure is the image of a finite measure of the class of `dt dx`:
an area in the sector, and a length on the half-line, where the maps `x ↦ ret (t, x)` are constant.

## What is proved (no `sorry` in this file)

* `causality`, `le_iff_exists`, `lt_iff_exists`; `le_top_iff`: the order is the one induced by `ℝ²`.
* `pushUp`, `causallyArcConnected`, `chronalNeighbours`, `tarentin`, `noCausalEndpoint`, `globallyHyperbolic`.
* **`exists_admissible`**: one measure admissible in the past and in the future.
* `time` is a Cauchy time function, strictly increasing along `≤`, and each of its levels is a Cauchy surface (`isCauchyTimeFunction_time`,
  `time_lt`, `isCauchySurface_time`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

namespace NoSplitting

open Set TopologicalSpace Topology Filter MeasureTheory Causality

/-! ### The space and the retraction -/

/-- The half-width at time `t`: `0` for `t ≤ 0`, then `t/2`. -/
noncomputable def width (t : ℝ) : ℝ := max t 0 / 2

theorem width_nonneg (t : ℝ) : 0 ≤ width t := div_nonneg (le_max_right _ _) zero_le_two

theorem width_of_nonpos {t : ℝ} (h : t ≤ 0) : width t = 0 := by simp [width, h]

theorem width_of_nonneg {t : ℝ} (h : 0 ≤ t) : width t = t / 2 := by simp [width, h]

theorem continuous_width : Continuous width := by unfold width; fun_prop

theorem abs_width_sub_le (t t' : ℝ) : |width t - width t'| ≤ 1 / 2 * |t - t'| := by
  have h := abs_max_sub_max_le_max t 0 t' 0
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg (t - t'))] at h
  rw [width, width, ← sub_div, abs_div, abs_of_pos (zero_lt_two' ℝ)]
  linarith

/-- **The time-like line which opens into a sector**. -/
abbrev Sector : Type := {p : ℝ × ℝ // |p.2| ≤ width p.1}

/-- `x` cut to `[-width t, width t]`. -/
noncomputable def cut (t x : ℝ) : ℝ := max (-width t) (min x (width t))

theorem abs_cut_le (t x : ℝ) : |cut t x| ≤ width t :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith [width_nonneg t]) (min_le_right _ _)⟩

theorem cut_eq {t x : ℝ} (h : |x| ≤ width t) : cut t x = x := by
  rw [cut, min_eq_left (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

theorem continuous_cut : Continuous fun p : ℝ × ℝ => cut p.1 p.2 := by
  have := continuous_width
  unfold cut; fun_prop

theorem abs_cut_sub_le (t x t' x' : ℝ) : |cut t x - cut t' x'| ≤ max |x - x'| (1 / 2 * |t - t'|) := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ((abs_min_sub_min_le_max _ _ _ _).trans
    (max_le (le_max_left _ _) ((abs_width_sub_le t t').trans (le_max_right _ _)))))
  rw [show -width t - -width t' = -(width t - width t') by ring, abs_neg]
  exact (abs_width_sub_le t t').trans (le_max_right _ _)

/-- The inclusion in `ℝ²`. -/
def incl : C(Sector, ℝ × ℝ) := ⟨Subtype.val, continuous_subtype_val⟩

/-- **The retraction** of `ℝ²` on `Sector`. -/
noncomputable def ret : C(ℝ × ℝ, Sector) :=
  ⟨fun p => ⟨(p.1, cut p.1 p.2), abs_cut_le _ _⟩, by
    exact (continuous_fst.prodMk continuous_cut).subtype_mk _⟩

theorem incl_ret (p : ℝ × ℝ) : incl (ret p) = (p.1, cut p.1 p.2) := rfl

theorem ret_of_mem {p : ℝ × ℝ} (h : |p.2| ≤ width p.1) : ret p = ⟨p, h⟩ := Subtype.ext (Prod.ext rfl (cut_eq h))

theorem ret_incl (x : Sector) : ret (incl x) = x := ret_of_mem x.2

/-- `ret` sends the graph of an `L`-Lipschitz map to that of a `max L (1/2)`-Lipschitz one, in the same `ret⁻¹(W)`. -/
theorem staticCurve_cut {W : Opens Sector} {L : ℝ} {γ : ℝ → ℝ} {a b : ℝ}
    (hγ : StaticCurve L ((W.comap ret : Opens (ℝ × ℝ)) : Set (ℝ × ℝ)) γ a b) :
    StaticCurve (max L (1 / 2)) ((W.comap ret : Opens (ℝ × ℝ)) : Set (ℝ × ℝ)) (fun t => cut t (γ t)) a b where
  lip τ hτ τ' hτ' := by
    rw [Real.dist_eq]
    refine (abs_cut_sub_le _ _ _ _).trans (max_le ?_ ?_)
    · have := hγ.lip τ hτ τ' hτ'
      rw [Real.dist_eq] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  mem τ hτ := by
    have h : ret (τ, γ τ) ∈ W := hγ.mem τ hτ
    change ret (incl (ret (τ, γ τ))) ∈ W
    rwa [ret_incl]

/-- **`ℝ²` retracts on `Sector`, without making a signal faster than light.** -/
theorem isRetraction : (staticCausality ℝ).IsRetraction incl ret where
  left_inv := ret_incl
  map_le W p q hpq := by
    obtain ⟨h1, γ, hp, hq, hγ⟩ := hpq
    have := staticCurve_cut hγ
    rw [max_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1)] at this
    exact ⟨h1, fun t => cut t (γ t), congrArg (cut p.1) hp, congrArg (cut q.1) hq, this⟩
  map_lt W p q hpq := by
    obtain ⟨h1, L, hL, γ, hp, hq, hγ⟩ := hpq
    exact ⟨h1, _, max_lt hL (by norm_num : (1 / 2 : ℝ) < 1), fun t => cut t (γ t), congrArg (cut p.1) hp, congrArg (cut q.1) hq, staticCurve_cut hγ⟩

/-! ### The causality -/

/-- **The causality of `Sector`.** -/
noncomputable def causality : Causality Sector := isRetraction.causality

variable {W : Opens Sector} {x y : Sector}

/-- The causal relation is given by the graphs of the 1-Lipschitz maps in `Sector`. -/
theorem le_iff_exists : causality.le W x y ↔ staticLe (Subtype.val '' (W : Set Sector)) x.1 y.1 := by
  constructor
  · rintro ⟨h1, γ, hp, hq, hγ⟩
    have h := staticCurve_cut hγ
    rw [max_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1)] at h
    refine ⟨h1, _, (congrArg (cut x.1.1) hp).trans (cut_eq x.2), (congrArg (cut y.1.1) hq).trans (cut_eq y.2), h.lip, fun τ hτ => ?_⟩
    exact ⟨ret (τ, γ τ), hγ.mem τ hτ, rfl⟩
  · rintro ⟨h1, γ, hp, hq, hγ⟩
    refine ⟨h1, γ, hp, hq, hγ.lip, fun τ hτ => ?_⟩
    obtain ⟨z, hz, hz'⟩ := hγ.mem τ hτ
    change ret (τ, γ τ) ∈ W
    rw [← hz']; exact (ret_incl z).symm ▸ hz

/-- The chronological relation is given by the graphs of the `k`-Lipschitz maps in `Sector`, `k < 1`. -/
theorem lt_iff_exists : causality.lt W x y ↔ staticLt (Subtype.val '' (W : Set Sector)) x.1 y.1 := by
  constructor
  · rintro ⟨h1, L, hL, γ, hp, hq, hγ⟩
    refine ⟨h1, _, max_lt hL (by norm_num : (1 / 2 : ℝ) < 1), _, (congrArg (cut x.1.1) hp).trans (cut_eq x.2),
      (congrArg (cut y.1.1) hq).trans (cut_eq y.2), (staticCurve_cut hγ).lip, fun τ hτ => ?_⟩
    exact ⟨ret (τ, γ τ), hγ.mem τ hτ, rfl⟩
  · rintro ⟨h1, L, hL, γ, hp, hq, hγ⟩
    refine ⟨h1, L, hL, γ, hp, hq, hγ.lip, fun τ hτ => ?_⟩
    obtain ⟨z, hz, hz'⟩ := hγ.mem τ hτ
    change ret (τ, γ τ) ∈ W
    rw [← hz']; exact (ret_incl z).symm ▸ hz

/-- On the whole of `Sector` the order is that of `ℝ²`. -/
theorem le_top_iff : causality.le ⊤ x y ↔ |x.1.2 - y.1.2| ≤ y.1.1 - x.1.1 :=
  isRetraction.le_top_iff.trans staticCausality.le_top_iff

theorem pushUp : causality.PushUp := isRetraction.pushUp staticCausality.pushUp

theorem causallyArcConnected : causality.CausallyArcConnected := isRetraction.causallyArcConnected staticCausality.causallyArcConnected

theorem globallyHyperbolic : causality.GloballyHyperbolic := isRetraction.globallyHyperbolic staticCausality.globallyHyperbolic

theorem chronalNeighbours : causality.ChronalNeighbours := isRetraction.chronalNeighbours staticCausality.chronalNeighbours

theorem tarentin : causality.Tarentin := chronalNeighbours.tarentin

/-! ### The time -/

/-- The time. -/
def time (x : Sector) : ℝ := x.1.1

theorem continuous_time : Continuous time := continuous_fst.comp continuous_subtype_val

theorem time_lt (x y : Sector) (h : causality.le ⊤ x y) (hne : x ≠ y) : time x < time y := by
  have h1 := le_top_iff.1 h
  refine lt_of_le_of_ne (by have := abs_nonneg (x.1.2 - y.1.2); unfold time; linarith) fun h2 => hne ?_
  have h2' : x.1.1 = y.1.1 := h2
  rw [h2', sub_self] at h1
  exact Subtype.ext (Prod.ext h2' (sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _)))))

theorem noPast (x : Sector) : causality.Jminus ⊤ {x} ≠ {x} := fun h => by
  have h1 : causality.le ⊤ (ret (x.1.1 - 1, x.1.2)) x := by
    have := isRetraction.le_map (W := ⊤) (p := (x.1.1 - 1, x.1.2)) (q := incl x)
      (staticCausality.le_top_iff.2 (by simp [incl]))
    rwa [ret_incl] at this
  have h2 : ret (x.1.1 - 1, x.1.2) = x := h.subset (Precausality.mem_Jminus_singleton.2 h1)
  have h3 : x.1.1 - 1 = x.1.1 := congrArg time h2
  linarith

theorem noFuture (x : Sector) : causality.Jplus ⊤ {x} ≠ {x} := fun h => by
  have h1 : causality.le ⊤ x (ret (x.1.1 + 1, x.1.2)) := by
    have := isRetraction.le_map (W := ⊤) (p := incl x) (q := (x.1.1 + 1, x.1.2))
      (staticCausality.le_top_iff.2 (by simp [incl]))
    rwa [ret_incl] at this
  have h2 : ret (x.1.1 + 1, x.1.2) = x := h.subset (Precausality.mem_Jplus_singleton.2 h1)
  have h3 : x.1.1 + 1 = x.1.1 := congrArg time h2
  linarith

theorem isTimeFunction_time : causality.IsTimeFunction time :=
  isRetraction.isTimeFunction staticCausality.isCauchyTimeFunction_fst.1 fun _ => rfl

/-- The slabs of the time are compact. -/
theorem isCompact_slab (a b : ℝ) : IsCompact (time ⁻¹' Icc a b) := by
  have hcl : IsClosedEmbedding incl := isRetraction.isClosedEmbedding
  refine (hcl.isCompact_preimage (isCompact_Icc.prod (isCompact_Icc (a := -width b) (b := width b)))).of_isClosed_subset
    (isClosed_Icc.preimage continuous_time) fun x hx => ⟨hx, ?_⟩
  have hw : width x.1.1 ≤ width b := div_le_div_of_nonneg_right (max_le_max hx.2 le_rfl) zero_le_two
  exact abs_le.1 (x.2.trans hw)

/-- **The time is a Cauchy time function.** -/
theorem isCauchyTimeFunction_time : causality.IsCauchyTimeFunction time :=
  isTimeFunction_time.isCauchyTimeFunction_of_isCompact isCompact_slab globallyHyperbolic tarentin causallyArcConnected noPast noFuture

/-- **Each level of the time is a Cauchy surface.** -/
theorem isCauchySurface_time (s : ℝ) : causality.IsCauchySurface (time ⁻¹' {s}) :=
  isCauchyTimeFunction_time.isCauchySurface_level causallyArcConnected (globallyHyperbolic.stronglyCausal tarentin) noPast noFuture time_lt s

/-! ### The measure -/

/-- **One measure of `Sector` is admissible in the past and in the future.** -/
theorem exists_admissible : ∃ μ : Measure Sector, causality.AdmissiblePast μ ∧ causality.AdmissibleFuture μ := by
  let lam : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  have h1 : lam.toFinite ≪ lam := toFinite_absolutelyContinuous _
  have h2 : lam ≪ lam.toFinite := absolutelyContinuous_toFinite _
  have hpos : ∀ O : Set (ℝ × ℝ), IsOpen O → O.Nonempty → 0 < lam.toFinite O := fun O hO hne =>
    pos_iff_ne_zero.2 fun h0 => (hO.measure_pos lam hne).ne' (h2 h0)
  haveI : LocallyCompactSpace Sector := isRetraction.isClosedEmbedding.locallyCompactSpace
  have hreg : (lam.toFinite.map ret).Regular := inferInstance
  exact ⟨lam.toFinite.map ret,
    isRetraction.admissiblePast_map staticCausality.pushUp staticCausality.chronalNeighbours.1 staticCausality.isCausal
      (globallyHyperbolic.isClosed_Jminus_singleton tarentin) hreg hpos fun P hP => h1 (MeasuresEAlpha.static_prod_frontier_of_past _ hP),
    isRetraction.admissibleFuture_map staticCausality.pushUp staticCausality.chronalNeighbours.2 staticCausality.isCausal
      (globallyHyperbolic.isClosed_Jplus_singleton tarentin) hreg hpos fun P hP => h1 (MeasuresEAlpha.static_prod_frontier_of_future _ hP)⟩

end NoSplitting

end Causal
