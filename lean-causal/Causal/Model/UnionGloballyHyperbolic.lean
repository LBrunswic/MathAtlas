import Causal.UnionGloballyHyperbolic
import Causal.CauchySliceCausal
import Causal.Model.CompactSlabs
import Causal.Model.FlatTimeCylinder

/-!
# The union of globally hyperbolic developments: two counterexamples and the instances

Programme target `T-abs-ers-union-gh`: the models of `Causal.UnionGloballyHyperbolic`. This is
a model module (it imports `Causal.Flat.*` and `Causal.Model.*`); no ETT-layer module may import it.
**No label is marked.**

* `timeCylinder_union_counterexample`: the hypothesis that `S` is a Cauchy surface of the overlaps
  cannot be dropped. In the flat time cylinder `ℤe₀\𝐌ⁿ`, the complements of the slices `{t = 2/3}` and
  `{t = 1/3}` are globally hyperbolic with Cauchy surface `{t = 0}`, and their union is the cylinder,
  which is not causal. Every dimension is covered; for `d = 0` it is the timelike circle.
* `timelikeLineTop_union_counterexample`: the gluing of the union cannot be dropped.
* `timelikeLine_globallyHyperbolicOn_iSup`, `minkowski_globallyHyperbolicOn_sup`: instances with two
  open sets, neither contained in the other.
* `timelikeLine_ers_theorem_4_77_globallyHyperbolic`,
  `timelikeLine_ers_theorem_4_75_globallyHyperbolic`: instances of the two skeletons.

## SCOPE (disclosed)

* In `timeCylinder_union_counterexample`, that `S` is not a Cauchy surface of `U₁ ∩ U₂` is deduced from
  the theorem itself.
* `timelikeLineTop` does not glue. When gluing becomes a field of `Causality` (DEC-167,
  `docs/GLUING-DESIGN.md`, step 3) it is a precausality only.
  `timelikeLineTop_le_iff` and `timelikeLineTop_union_counterexample` are restated about precausalities,
  under the same names in `NoGluing`, in `Causal.Model.UnionTimelikeLineTop`.
* The instance of Theorem 4.75 has the data of `timelikeLine_ers_theorem_4_75`: one patch is `ℝ`
  itself. No `sorry`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Causality

universe u v

/-! ## 2. The overlap hypothesis cannot be dropped: the time cylinder -/

section Cylinder

open Flat Flat.FlatQuotient

variable (d : ℕ)

/-- The projection `𝐌ⁿ → ℤe₀\𝐌ⁿ`. -/
noncomputable def cylProj (x : Minkowski d) : TimeCylinder d := proj (timeGroup d) ⊤ ⟨x, trivial⟩

theorem cylProj_isEMorphism : IsEMorphism (minkowski d) (timeCylinder d) (cylProj d) := by
  have hj : IsLocalIsometry d (fun x : Minkowski d => (⟨x, trivial⟩ : (⊤ : Opens (Minkowski d)))) :=
    isLocalIsometry_iff_eventually.2 ⟨Continuous.subtype_mk continuous_id _, fun x => ⟨1,
      Filter.Eventually.of_forall fun y => by rw [one_smul]; rfl⟩⟩
  have h := ((isLocalIsometry_proj (timeGroup d) ⊤).comp hj).isEMorphism
  rwa [flatCausality_self] at h

theorem cylProj_eq_iff {x y : Minkowski d} :
    cylProj d x = cylProj d y ↔ ∃ n : ℤ, (n : ℝ) • timeVec d + y = x := by
  rw [eq_comm, cylProj, cylProj, proj_eq_proj_iff']
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, h⟩
    exact ⟨Multiplicative.toAdd n, h⟩
  · rintro ⟨n, h⟩
    exact ⟨timeTranslation d (Multiplicative.ofAdd n), ⟨_, rfl⟩, h⟩

/-- The image in the cylinder of the slab `{a < t < b}`. -/
noncomputable def cylSlab (a b : ℝ) : Opens (TimeCylinder d) :=
  (cylProj_isEMorphism d).imageOpens (timeSlab d a b) le_top

/-- The image in the cylinder of the slice `{t = 0}`. -/
noncomputable def cylSlice : Set (TimeCylinder d) := cylProj d '' {p | p.1 = 0}

variable {d} {a b : ℝ}

theorem cylProj_injOn (hab : b ≤ a + 1) : InjOn (cylProj d) (timeSlab d a b) := by
  intro x hx y hy hxy
  obtain ⟨n, hn⟩ := (cylProj_eq_iff d).1 hxy
  have h1 : (n : ℝ) + y.1 = x.1 := by
    have := congrArg Prod.fst hn; simpa [timeVec] using this
  obtain ⟨hx1, hx2⟩ := mem_timeSlab.1 hx
  obtain ⟨hy1, hy2⟩ := mem_timeSlab.1 hy
  have h2 : (n : ℝ) < 1 := by linarith
  have h3 : (-1 : ℝ) < n := by linarith
  have h4 : n < 1 := by exact_mod_cast h2
  have h5 : -1 < n := by exact_mod_cast h3
  obtain rfl : n = 0 := by omega
  rw [← hn]; simp

theorem cylSlab_globallyHyperbolicOn (hab : b ≤ a + 1) :
    (timeCylinder d).GloballyHyperbolicOn (cylSlab d a b) :=
  ((cylProj_isEMorphism d).mono le_top).globallyHyperbolicOn_image (cylProj_injOn hab) rfl
    ((timeCylinder_causallyArcConnected (d := d)).mono le_top).absolutelyMinimalOn
    globallyHyperbolicOn_timeSlab

theorem cylSlab_isCauchySurfaceOn (hab : b ≤ a + 1) (ha : a < 0) (hb : 0 < b) :
    (timeCylinder d).IsCauchySurfaceOn (cylSlab d a b) (cylSlice d) :=
  (((cylProj_isEMorphism d).mono le_top).isCauchySurfaceOn_image_iff (cylProj_injOn hab) le_rfl rfl
    fun p (hp : p.1 = 0) => mem_timeSlab.2 ⟨hp ▸ ha, hp ▸ hb⟩).1 (isCauchySurfaceOn_timeSlab ha hb)

/-- **The hypothesis on the overlaps cannot be dropped.** In the flat time cylinder, let `S` be the
slice `{t = 0}`, and let `U₁`, `U₂` be the complements of the slices `{t = 2/3}` and `{t = 1/3}`. The
cylinder is Hausdorff, second countable, causally arc-connected, with push-up and chronal neighbours;
`U₁` and `U₂` are globally hyperbolic and `S` is a Cauchy surface of both. Their union is the
cylinder, which is not causal; so `S` is not a Cauchy surface of `U₁ ∩ U₂`. -/
theorem timeCylinder_union_counterexample (d : ℕ) :
    ((timeCylinder d).CausallyArcConnected ∧ (timeCylinder d).PushUp ∧
      (timeCylinder d).ChronalNeighbours) ∧
    ∃ (U₁ U₂ : Opens (TimeCylinder d)) (S : Set (TimeCylinder d)), S ⊆ U₁ ∧ S ⊆ U₂ ∧
      (timeCylinder d).GloballyHyperbolicOn U₁ ∧ (timeCylinder d).GloballyHyperbolicOn U₂ ∧
      (timeCylinder d).IsCauchySurfaceOn U₁ S ∧ (timeCylinder d).IsCauchySurfaceOn U₂ S ∧
      U₁ ⊔ U₂ = ⊤ ∧ ¬ (timeCylinder d).IsCausal ∧
      ¬ (timeCylinder d).GloballyHyperbolicOn (U₁ ⊔ U₂) ∧
      ¬ (timeCylinder d).IsCauchySurfaceOn (U₁ ⊓ U₂) S := by
  haveI : T2Space (TimeCylinder d) := timeCylinder_t2Space
  have hsub : ∀ {a b : ℝ}, a < 0 → 0 < b → cylSlice d ⊆ cylSlab d a b := fun ha hb =>
    image_mono fun p (hp : p.1 = 0) => mem_timeSlab.2 ⟨hp ▸ ha, hp ▸ hb⟩
  have hG₁ := cylSlab_globallyHyperbolicOn (d := d) (a := -1 / 3) (b := 2 / 3) (by norm_num)
  have hG₂ := cylSlab_globallyHyperbolicOn (d := d) (a := -2 / 3) (b := 1 / 3) (by norm_num)
  have hS₁ := cylSlab_isCauchySurfaceOn (d := d) (a := -1 / 3) (b := 2 / 3) (by norm_num)
    (by norm_num) (by norm_num)
  have hS₂ := cylSlab_isCauchySurfaceOn (d := d) (a := -2 / 3) (b := 1 / 3) (by norm_num)
    (by norm_num) (by norm_num)
  have htop : cylSlab d (-1 / 3) (2 / 3) ⊔ cylSlab d (-2 / 3) (1 / 3) = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨⟨x, -⟩, rfl⟩ := proj_surjective (timeGroup d) ⊤ z
    -- the representative with `t ∈ [-1/3, 2/3[`
    set n : ℤ := ⌊x.1 + 1 / 3⌋
    have h1 : (n : ℝ) ≤ x.1 + 1 / 3 := Int.floor_le _
    have h2 : x.1 + 1 / 3 < n + 1 := Int.lt_floor_add_one _
    have hrep : cylProj d (((-n : ℤ) : ℝ) • timeVec d + x) = cylProj d x :=
      (cylProj_eq_iff d).2 ⟨-n, rfl⟩
    have ht : (((-n : ℤ) : ℝ) • timeVec d + x).1 = x.1 - n := by
      simp [timeVec]; ring
    show cylProj d x ∈ _
    rw [← hrep]
    rcases h1.lt_or_eq with h | h
    · exact Or.inl ⟨_, mem_timeSlab.2 (by rw [ht]; constructor <;> linarith), rfl⟩
    · exact Or.inr ⟨_, mem_timeSlab.2 (by rw [ht]; constructor <;> linarith), rfl⟩
  have hnot : ¬ (timeCylinder d).GloballyHyperbolicOn
      (cylSlab d (-1 / 3) (2 / 3) ⊔ cylSlab d (-2 / 3) (1 / 3)) := by
    rw [htop]; exact timeCylinder_not_globallyHyperbolic
  refine ⟨⟨timeCylinder_causallyArcConnected, timeCylinder_pushUp, timeCylinder_chronalNeighbours⟩,
    _, _, _, hsub (by norm_num) (by norm_num), hsub (by norm_num) (by norm_num), hG₁, hG₂, hS₁, hS₂,
    htop, timeCylinder_not_isCausal, hnot, fun hpair => hnot ?_⟩
  have hC : ∀ V : Opens (TimeCylinder d), (timeCylinder d).CausallyArcConnectedOn V := fun _ =>
    timeCylinder_causallyArcConnected.mono le_top
  have hP : ∀ V : Opens (TimeCylinder d), (timeCylinder d).PushUpOn V := fun _ O _ =>
    pushUp_iff.1 timeCylinder_pushUp O
  exact (globallyHyperbolicOn_sup (hC _).absolutelyMinimalOn hG₁ hG₂ (hC _) (hC _) (hP _) (hP _)
    (timeCylinder_chronalNeighbours.chronalNeighboursOn _)
    (timeCylinder_chronalNeighbours.chronalNeighboursOn _) hS₁ hS₂ hpair).2.2.2

end Cylinder

/-! ## 3. Gluing cannot be dropped: the timelike line with `ℝ` totally related -/

/-- The half-lines `]-∞, 1[` and `]-1, +∞[`. -/
def halfLines : Bool → Opens ℝ := fun b => cond b ⟨Iio 1, isOpen_Iio⟩ ⟨Ioi (-1), isOpen_Ioi⟩

theorem iSup_halfLines : (⨆ b, halfLines b) = ⊤ := by
  refine eq_top_iff.2 fun x _ => Opens.mem_iSup.2 ?_
  rcases lt_or_ge x 1 with h | h
  · exact ⟨true, h⟩
  · exact ⟨false, show (-1 : ℝ) < x by linarith⟩

/-- An order-connected open set of the timelike line containing `0` has `{0}` as Cauchy surface:
`timelikeLine_isCauchySurfaceOn_of_ordConnected` (`Causal.Ers482Solution`) without its boundedness
hypotheses. -/
theorem timelikeLine_isCauchySurfaceOn_zero_of_ordConnected {V : Opens ℝ}
    (hV : (V : Set ℝ).OrdConnected) (h0 : (0 : ℝ) ∈ V) : timelikeLine.IsCauchySurfaceOn V {0} := by
  refine IsCauchySurfaceOn.of_causallyConvexIn (B := ⊤) timelikeLine_isCauchySurface_zero
    ⟨subset_univ _, fun p hp q hq => ?_⟩ (singleton_subset_iff.2 h0)
  rw [timelikeLine_diamond_top]
  exact hV.out hp hq

theorem halfLines_isCauchySurfaceOn (b b' : Bool) :
    timelikeLine.IsCauchySurfaceOn (halfLines b ⊓ halfLines b') {0} := by
  refine timelikeLine_isCauchySurfaceOn_zero_of_ordConnected ?_ ?_
  · cases b <;> cases b' <;>
      simp only [halfLines, cond_true, cond_false, Opens.coe_inf, Opens.coe_mk] <;>
      first | exact ordConnected_Iio.inter ordConnected_Iio | exact ordConnected_Ioi.inter ordConnected_Ioi
            | exact ordConnected_Iio.inter ordConnected_Ioi | exact ordConnected_Ioi.inter ordConnected_Iio
  · cases b <;> cases b' <;> constructor <;> norm_num [halfLines]

/-- **An instance of `globallyHyperbolicOn_iSup`** (kb/0011): the timelike line is the union of
`]-∞, 1[` and `]-1, +∞[`, neither of which contains the other, and `S = {0}`. -/
theorem timelikeLine_globallyHyperbolicOn_iSup :
    (∀ b, timelikeLine.CausallyConvexIn (halfLines b : Set ℝ) (⨆ b, halfLines b)) ∧
      timelikeLine.IsCauchySurfaceOn (⨆ b, halfLines b) {0} ∧
      timelikeLine.GloballyHyperbolicOn (⨆ b, halfLines b) :=
  globallyHyperbolicOn_iSup_of_ladder halfLines timelikeLine_causallyArcConnected
    timelikeLine_pushUp timelikeLine_chronalNeighbours
    (fun _ => timelikeLine_globallyHyperbolicOn _)
    (fun b => by simpa using halfLines_isCauchySurfaceOn b b) halfLines_isCauchySurfaceOn

theorem timelikeLineTop_le_iff {V : Opens ℝ} (hV : V ≠ ⊤) {x y : ℝ} :
    timelikeLineTop.le V x y ↔ timelikeLine.le V x y :=
  ⟨fun h => h.resolve_left hV, Or.inr⟩

theorem halfLines_ne_top {b : Bool} {V : Opens ℝ} (hV : V ≤ halfLines b) : V ≠ ⊤ := by
  rintro rfl
  cases b
  · have : (-1 : ℝ) < -1 := hV (show (-1 : ℝ) ∈ (⊤ : Opens ℝ) from trivial)
    exact lt_irrefl _ this
  · have : (1 : ℝ) < 1 := hV (show (1 : ℝ) ∈ (⊤ : Opens ℝ) from trivial)
    exact lt_irrefl _ this

/-- **The gluing of the union cannot be dropped** (hypothesis `hW` of `globallyHyperbolicOn_iSup`).
`timelikeLineTop` is the timelike line on every proper open set, and relates all the points of `ℝ`
in `ℝ`. It is a causality by the axioms of `Causality`, and it does not glue. On the half-lines
`]-∞, 1[` and `]-1, +∞[`, whose union is `ℝ`, with `S = {0}`, every other hypothesis of
`globallyHyperbolicOn_iSup` holds, and the union is not globally hyperbolic. -/
theorem timelikeLineTop_union_counterexample :
    (∀ b, timelikeLineTop.GloballyHyperbolicOn (halfLines b)) ∧
    (∀ b, timelikeLineTop.CausallyArcConnectedOn (halfLines b)) ∧
    (∀ b, timelikeLineTop.PushUpOn (halfLines b)) ∧
    (∀ b, timelikeLineTop.ChronalNeighboursOn (halfLines b)) ∧
    (∀ b, timelikeLineTop.IsCauchySurfaceOn (halfLines b) {0}) ∧
    (∀ b b', timelikeLineTop.IsCauchySurfaceOn (halfLines b ⊓ halfLines b') {0}) ∧
    ¬ timelikeLineTop.GloballyHyperbolicOn (⨆ b, halfLines b) ∧
    ¬ timelikeLineTop.AbsolutelyMinimalOn (⨆ b, halfLines b) := by
  have hle : ∀ b, ∀ V : Opens ℝ, V ≤ halfLines b → ∀ x y,
      timelikeLine.le V x y ↔ timelikeLineTop.le V x y := fun b V hV x y =>
    (timelikeLineTop_le_iff (halfLines_ne_top hV)).symm
  have hG : ∀ b, timelikeLineTop.GloballyHyperbolicOn (halfLines b) := by
    intro b
    have h := timelikeLine_globallyHyperbolicOn (halfLines b)
    refine ⟨fun x y h₁ h₂ => h.1 ((hle b _ le_rfl x y).2 h₁) ((hle b _ le_rfl y x).2 h₂),
      fun p q => ?_⟩
    have : timelikeLineTop.diamond (halfLines b) p q = timelikeLine.diamond (halfLines b) p q := by
      ext z; rw [mem_diamond, mem_diamond, hle b _ le_rfl, hle b _ le_rfl]
    rw [this]; exact h.2 p q
  have hC : ∀ b, timelikeLineTop.CausallyArcConnectedOn (halfLines b) := by
    intro b
    refine causallyArcConnectedOn_iff.2 fun V hV p q => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨c, hc, h0, h1⟩ := (timelikeLine_causallyArcConnected V le_top p q).1.1
        ((hle b V hV p q).2 h)
      exact ⟨c, causalCurveOn_of_agree (fun O hO => hle b O (hO.trans hV)) hc, h0, h1⟩
    · obtain ⟨c, hc, h0, h1⟩ := (timelikeLine_causallyArcConnected V le_top p q).2.1 h
      exact ⟨c, ⟨hc.mem, hc.rel⟩, h0, h1⟩
  have hP : ∀ b, timelikeLineTop.PushUpOn (halfLines b) := fun b V hV x y z =>
    ⟨fun h₁ h₂ => (pushUp_iff.1 timelikeLine_pushUp V).1 h₁ ((hle b V hV y z).2 h₂),
      fun h₁ h₂ => (pushUp_iff.1 timelikeLine_pushUp V).2 ((hle b V hV x y).2 h₁) h₂⟩
  have hN : ∀ b, timelikeLineTop.ChronalNeighboursOn (halfLines b) := fun b =>
    timelikeLine_chronalNeighbours.chronalNeighboursOn (halfLines b)
  have hS₂ : ∀ b b', timelikeLineTop.IsCauchySurfaceOn (halfLines b ⊓ halfLines b') {0} :=
    fun b b' => isCauchySurfaceOn_of_agree (fun V hV => hle b V (hV.trans inf_le_left))
      (halfLines_isCauchySurfaceOn b b')
  have hS : ∀ b, timelikeLineTop.IsCauchySurfaceOn (halfLines b) {0} := fun b => by
    simpa using hS₂ b b
  have hnot : ¬ timelikeLineTop.GloballyHyperbolicOn (⨆ b, halfLines b) := by
    rw [iSup_halfLines]
    exact fun h => timelikeLineTop_not_isCausal h.1
  exact ⟨hG, hC, hP, hN, hS, hS₂, hnot, fun hW =>
    hnot (globallyHyperbolicOn_iSup halfLines hW hG hC hP hN hS hS₂).2.2⟩

/-! ## 4. Instances -/

/-- **An instance of the two-piece form**: in Minkowski space the slabs `{-1 < t < 2}` and
`{-2 < t < 1}`, with `S = {t = 0}`. -/
theorem minkowski_globallyHyperbolicOn_sup (d : ℕ) :
    (minkowski d).CausallyConvexIn (Flat.timeSlab d (-1) 2 : Set (Minkowski d))
        (Flat.timeSlab d (-1) 2 ⊔ Flat.timeSlab d (-2) 1) ∧
      (minkowski d).CausallyConvexIn (Flat.timeSlab d (-2) 1 : Set (Minkowski d))
        (Flat.timeSlab d (-1) 2 ⊔ Flat.timeSlab d (-2) 1) ∧
      (minkowski d).IsCauchySurfaceOn (Flat.timeSlab d (-1) 2 ⊔ Flat.timeSlab d (-2) 1)
        {p | p.1 = 0} ∧
      (minkowski d).GloballyHyperbolicOn (Flat.timeSlab d (-1) 2 ⊔ Flat.timeSlab d (-2) 1) := by
  have hC : ∀ V : Opens (Minkowski d), (minkowski d).CausallyArcConnectedOn V := fun _ =>
    minkowski_causallyArcConnected.mono le_top
  have hP : ∀ V : Opens (Minkowski d), (minkowski d).PushUpOn V := fun _ O _ =>
    pushUp_iff.1 minkowski_pushUp O
  have hinf : Flat.timeSlab d (-1) 2 ⊓ Flat.timeSlab d (-2) 1 = Flat.timeSlab d (-1) 1 := by
    ext p
    simp only [Opens.coe_inf, mem_inter_iff, SetLike.mem_coe, Flat.mem_timeSlab]
    constructor
    · rintro ⟨⟨h, -⟩, -, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨h, by linarith⟩, by linarith, h'⟩
  refine globallyHyperbolicOn_sup (hC _).absolutelyMinimalOn Flat.globallyHyperbolicOn_timeSlab
    Flat.globallyHyperbolicOn_timeSlab (hC _) (hC _) (hP _) (hP _)
    (minkowski_chronalNeighbours.chronalNeighboursOn _)
    (minkowski_chronalNeighbours.chronalNeighboursOn _)
    (Flat.isCauchySurfaceOn_timeSlab (by norm_num) (by norm_num))
    (Flat.isCauchySurfaceOn_timeSlab (by norm_num) (by norm_num)) ?_
  rw [hinf]
  exact Flat.isCauchySurfaceOn_timeSlab (by norm_num) (by norm_num)

/-- An open set of the timelike line of which `{0}` is a Cauchy surface, and which contains `0`, is an
interval. -/
theorem timelikeLine_ordConnected_of_isCauchySurfaceOn {V : Opens ℝ}
    (hS : timelikeLine.IsCauchySurfaceOn V {0}) : (V : Set ℝ).OrdConnected := by
  have h := splitBy_of_t1_secondCountable hS
  refine ⟨fun p hp q hq r hr => ?_⟩
  have key : ∀ x ∈ V, ∀ r, (0 ≤ r ∧ r ≤ x) ∨ (x ≤ r ∧ r ≤ 0) → r ∈ V := by
    intro x hx r hr
    rcases h x hx with hx' | hx'
    · obtain ⟨h0, hI⟩ := timelikeLine_le.1 (Precausality.mem_Jplus_singleton.1 hx')
      rcases hr with hr | hr
      · exact hI hr
      · exact hI ⟨h0.trans hr.1, hr.2.trans h0⟩
    · obtain ⟨h0, hI⟩ := timelikeLine_le.1 (Precausality.mem_Jminus_singleton.1 hx')
      rcases hr with hr | hr
      · exact hI ⟨h0.trans hr.1, hr.2.trans h0⟩
      · exact hI hr
  rcases le_total 0 r with h0 | h0
  · exact key q hq r (Or.inl ⟨h0, hr.2⟩)
  · exact key p hp r (Or.inr ⟨hr.1, h0⟩)

/-- **An instance of `ers_theorem_4_77_globallyHyperbolic`**: on the timelike line with `S = {0}`,
every hypothesis holds. -/
theorem timelikeLine_ers_theorem_4_77_globallyHyperbolic :
    IsGreatest {V | timelikeLine.IsGHDevelopment {0} V}
        (sSup {V | timelikeLine.IsGHDevelopment {0} V}) ∧
      ∀ V, timelikeLine.IsGHDevelopment {0} V →
        timelikeLine.CausallyConvexIn (V : Set ℝ)
          (sSup {V | timelikeLine.IsGHDevelopment {0} V}) :=
  ers_theorem_4_77_globallyHyperbolic (timelikeLine_causallyArcConnected.mono le_top)
    (fun O _ => pushUp_iff.1 timelikeLine_pushUp O)
    (timelikeLine_chronalNeighbours.chronalNeighboursOn _)
    ⟨⊤, subset_univ _, timelikeLine_globallyHyperbolicOn _, timelikeLine_isCauchySurface_zero⟩
    fun _ _ h h' => timelikeLine_isCauchySurfaceOn_zero_of_ordConnected
      ((timelikeLine_ordConnected_of_isCauchySurfaceOn h.2.2).inter
        (timelikeLine_ordConnected_of_isCauchySurfaceOn h'.2.2)) ⟨h.1 rfl, h'.1 rfl⟩

/-- **An instance of `ers_theorem_4_75_globallyHyperbolic`**: the data of
`timelikeLine_ers_theorem_4_75` (patches `ℝ` and `]-1, 1[`, solutions `id` and the clamp), with the
timelike line as causality of the patched solution, which glues. -/
theorem timelikeLine_ers_theorem_4_75_globallyHyperbolic :
    ∃ v : ℝ → ℝ, (∀ b, EqOn v (ersWitnessSolutions b) (ersWitnessPatches b)) ∧
      ({0} : Set ℝ) ⊆ ((⨆ b, ersWitnessPatches b : Opens ℝ) : Set ℝ) ∧
      (∀ b, timelikeLine.CausallyConvexIn (ersWitnessPatches b : Set ℝ)
        (⨆ b, ersWitnessPatches b)) ∧
      timelikeLine.IsCauchySurfaceOn (⨆ b, ersWitnessPatches b) {0} ∧
      timelikeLine.GloballyHyperbolicOn (⨆ b, ersWitnessPatches b) := by
  have hclamp : ∀ V : Opens ℝ, (V : Set ℝ) ⊆ Ioo (-1) 1 →
      EqOn (id : ℝ → ℝ) (fun x => max (-1) (min x 1)) V := fun V hV x hx => by
    obtain ⟨h1, h2⟩ := hV hx
    simp [min_eq_left h2.le, max_eq_right h1.le]
  have hinter : ∀ i j : Bool, i ≠ j →
      ((ersWitnessPatches i ⊓ ersWitnessPatches j : Opens ℝ) : Set ℝ) = Ioo (-1) 1 := by
    intro i j hij
    cases i <;> cases j <;> simp_all [ersWitnessPatches, ersWitnessIoo]
  have hcomp : ∀ i j, i ≠ j → ∀ x ∈ ersWitnessPatches i ⊓ ersWitnessPatches j,
      timelikeLine.RestartsIn (ersWitnessPatches i)
        (componentOpens (ersWitnessPatches i ⊓ ersWitnessPatches j) x) {0}
        (fun V => EqOn (ersWitnessSolutions i) (ersWitnessSolutions j) V) := by
    intro i j hij x hx
    have hA : componentOpens (ersWitnessPatches i ⊓ ersWitnessPatches j) x = ersWitnessIoo := by
      rw [componentOpens_eq_self (by rw [hinter i j hij]; exact isPreconnected_Ioo) hx]
      exact SetLike.coe_injective (hinter i j hij)
    rw [hA]
    refine timelikeLine_restartsIn_ersWitnessIoo fun V hV => ?_
    cases i <;> cases j
    · exact absurd rfl hij
    · exact (hclamp V hV).symm
    · exact hclamp V hV
    · exact absurd rfl hij
  have hdev : ∀ b, timelikeLine.IsCauchyLocalDevelopment (ersWitnessPatches b) {0} :=
    Bool.forall_bool.2 ⟨timelikeLine_isLocalDevelopment_ersWitnessIoo.isCauchyLocalDevelopment,
      timelikeLine_isLocalDevelopment_top.isCauchyLocalDevelopment⟩
  obtain ⟨v, hv, hS, h⟩ := ers_theorem_4_75_globallyHyperbolic (S := {0}) (fun _ => timelikeLine)
    ersWitnessPatches ersWitnessSolutions (fun _ _ => ⟨true, trivial⟩) hdev
    (fun _ => timelikeLine_absolutelyMinimalOn _) hcomp
  exact ⟨v, hv, hS, h timelikeLine (fun _ _ _ _ _ => Iff.rfl) (timelikeLine_absolutelyMinimalOn _)⟩

end Causal
