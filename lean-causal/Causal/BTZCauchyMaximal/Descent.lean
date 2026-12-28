import Causal.PastInextensibleMeetsCauchy
import Causal.CBG.CausalConvex
import Causal.SchwCausalLemmas

/-!
# An open set that misses only points without chronological past is a future set

Programme target `T-abs-btz-cauchy-maximal` (layer 1; ETT-layer imports only). **No label is marked.** The descent of BTZ points
of the author's arXiv 1605.05530, `lem:descente_BTZ` (`BTZ_HAL_1.tex:1275`), as causal topology.

`C.noPast` is the set of the points `x` with `I⁻(x) = ∅`; at a singular flat spacetime these are the BTZ points. `A ≤ B` are
open and `B ∖ A ⊆ C.noPast`. Then `x ∈ A`, `x ≤_B y` gives `y ∈ A`:

* `mem_of_le_of_globallyHyperbolicOn`: if `A` is globally hyperbolic. This is the hypothesis of the paper.
* `mem_of_le_of_isCauchySurfaceOn`: if `A` has a Cauchy surface; global hyperbolicity is not asked.

## The argument

Let `z` be the first point outside `A` of a causal curve of `B` from `x` to `y`, and `z ≪ r` along a chronal curve `c`. After
`z`, `c` is outside `C.noPast`, so in `A`.

* The points `w` of the first curve before `z` have `x ≤_A w ≤_A r`: they are in a compact diamond of `A`, so `z ∈ A`.
* Or: `s ≤_B z ≪_B s'` with `s`, `s'` on the Cauchy surface (`exists_mem_of_leave`, twice). A chronal curve from `s` to `s'` is in
  `A`, so `s = s'`, and `z = s ∈ A`.

Used: `B` causally arc-connected with push-up, `I⁺(x) ≠ ∅` for every `x`; Hausdorff, and for the second form second countable
and `≤` antisymmetric.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter TopologicalSpace

universe u

variable {M : Type u} [TopologicalSpace M]

namespace Causality

variable {C : Causality M} {A B W : Opens M} {S : Set M} {c : ℝ → M} {x y z : M}

variable (C) in
/-- The points without chronological past. -/
def noPast : Set M := {x | C.Iminus ⊤ {x} = ∅}

theorem notMem_noPast_of_lt (h : C.lt ⊤ x y) : y ∉ C.noPast := fun hy =>
  (hy ▸ Precausality.mem_Iminus_singleton.2 h : x ∈ (∅ : Set M))

theorem notMem_noPast_iff : x ∉ C.noPast ↔ ∃ y, C.lt ⊤ y x := by
  rw [noPast, mem_setOf_eq, ← ne_eq, ← nonempty_iff_ne_empty]
  exact exists_congr fun y => Precausality.mem_Iminus_singleton

/-- `C.noPast` is a past set, by push-up. -/
theorem mem_noPast_of_le (hP : C.PushUp) (h : C.le ⊤ x y) (hy : y ∈ C.noPast) : x ∈ C.noPast := by
  by_contra hx
  obtain ⟨w, hw⟩ := notMem_noPast_iff.1 hx
  exact notMem_noPast_of_lt ((pushUp_iff.1 hP ⊤).1 hw h) hy

theorem isClosed_noPast : IsClosed C.noPast := by
  rw [← isOpen_compl_iff, show C.noPastᶜ = ⋃ y, {x | C.lt ⊤ y x} from ext fun x => by
    rw [mem_compl_iff, notMem_noPast_iff, mem_iUnion]; rfl]
  exact isOpen_iUnion fun y => C.isOpen_lt_right ⊤ y

/-! ### A causal curve that leaves an open set -/

/-- A causal curve on `[a, b]` that is in `W` except at `a` is inextensible in `W` at `a`: `futureInextensible_of_leaving`
(`Causal.SchwCausalLemmas`), run backwards. -/
theorem pastInextensible_Ioc [T2Space M] {a b : ℝ} (hab : a < b) (hc : C.CausalCurveOn ⊤ c a b)
    (hW : ∀ t ∈ Ioc a b, c t ∈ W) (ha : c a ∉ W) : C.PastInextensible W (Ioc a b) c := by
  have h := dual_futureInextensible_Ico_iff.1 (futureInextensible_of_leaving (C := C.dual) (W := W) (γ := fun t => c (-t))
    (CurveOn.neg (r := C.le) (by rw [neg_neg, neg_neg]; exact hc)) (neg_lt_neg hab) le_top
    (fun t ht => hW (-t) ⟨lt_neg.1 ht.2, neg_le.1 ht.1⟩) (by rwa [neg_neg]))
  simpa only [neg_neg] using h

/-- **A causal curve that enters `W` at its beginning passes below a Cauchy surface of `W`**: some point of it, after the
first, is below a point of `S`. -/
theorem exists_mem_of_leave [T2Space M] [SecondCountableTopology M] (hC : C.CausallyArcConnected)
    (hanti : ∀ ⦃x y : M⦄, C.le W x y → C.le W y x → x = y) (hS : C.IsCauchySurfaceOn W S) {a b : ℝ} (hab : a < b)
    (hc : C.CausalCurveOn ⊤ c a b) (hW : ∀ t ∈ Ioc a b, c t ∈ W) (ha : c a ∉ W) :
    ∃ s ∈ S, ∃ t ∈ Ioc a b, C.le W (c t) s := by
  have hb : b ∈ Ioc a b := ⟨hab, le_rfl⟩
  rcases hS.mem_Jplus_union_Jminus (hW b hb) with h | ⟨s, hs, hbs⟩
  · obtain ⟨t, ht, htS⟩ := (pastInextensible_Ioc hab hc hW ha).exists_mem_of_mem_Jplus hS (hC.mono le_top) hanti ⟨b, hb, h⟩
    exact ⟨_, htS, t, ht, C.le_refl (hW t ht)⟩
  · exact ⟨s, hs, b, hb, hbs⟩

/-- The same in the past. -/
theorem exists_mem_of_leave_past [T2Space M] [SecondCountableTopology M] (hC : C.CausallyArcConnected)
    (hanti : ∀ ⦃x y : M⦄, C.le W x y → C.le W y x → x = y) (hS : C.IsCauchySurfaceOn W S) {a b : ℝ} (hab : a < b)
    (hc : C.CausalCurveOn ⊤ c a b) (hW : ∀ t ∈ Ico a b, c t ∈ W) (hb : c b ∉ W) :
    ∃ s ∈ S, ∃ t ∈ Ico a b, C.le W s (c t) := by
  have hc' : C.dual.CausalCurveOn ⊤ (fun t => c (-t)) (-b) (-a) :=
    CurveOn.neg (r := C.le) (by rw [neg_neg, neg_neg]; exact hc)
  obtain ⟨s, hs, t, ht, h⟩ := exists_mem_of_leave (C := C.dual) (dual_causallyArcConnectedOn.2 hC)
    (fun _ _ h1 h2 => hanti h2 h1) (dual_isCauchySurfaceOn.2 hS) (neg_lt_neg hab) hc'
    (fun t ht => hW (-t) ⟨le_neg.1 ht.2, neg_lt.1 ht.1⟩) (by rwa [neg_neg])
  exact ⟨s, hs, -t, ⟨le_neg.1 ht.2, neg_lt.1 ht.1⟩, h⟩

/-- **The first point outside `A`** of a causal curve of `B` from a point of `A`. -/
theorem exists_first_exit (hC : C.CausallyArcConnected) (hx : x ∈ A) (hy : y ∉ A) (hxy : C.le B x y) :
    ∃ (c : ℝ → M) (b : ℝ), 0 < b ∧ C.CausalCurveOn B c 0 b ∧ c 0 = x ∧ (∀ t ∈ Ico 0 b, c t ∈ A) ∧ c b ∉ A ∧
      C.le B (c b) y := by
  obtain ⟨c, hc, rfl, rfl⟩ := (hC B le_top x y).1.1 hxy
  have hcl : IsCompact (Icc (0 : ℝ) 1 ∩ c ⁻¹' (A : Set M)ᶜ) :=
    isCompact_Icc.of_isClosed_subset ((CurveOn.continuousOn C.isRelFamily_le hc).preimage_isClosed_of_isClosed isClosed_Icc
      A.isOpen.isClosed_compl) inter_subset_left
  obtain ⟨b, ⟨hb, hbA⟩, hmin⟩ := hcl.exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, hy⟩
  refine ⟨c, b, lt_of_le_of_ne hb.1 fun h => hbA (h ▸ hx), CurveOn.restrict hc le_rfl hb.2 le_rfl fun t ht =>
    hc.mem t ⟨ht.1, ht.2.trans hb.2⟩, rfl, fun t ht => ?_, hbA, hc.le_of_le hb.1 hb.2 le_rfl⟩
  by_contra h
  exact absurd (hmin ⟨⟨ht.1, ht.2.le.trans hb.2⟩, h⟩) (not_le.2 ht.2)

/-! ### The descent -/

/-- After a point `z ∉ A` of `B`, a chronal curve is in `A` for a while. -/
theorem exists_chronal_curve (hC : C.CausallyArcConnected) (hI : ∀ x, (C.Iplus ⊤ {x}).Nonempty)
    (hAB : ∀ x ∈ B, x ∉ A → x ∈ C.noPast) (hz : z ∈ B) :
    ∃ (c : ℝ → M) (b : ℝ), 0 < b ∧ C.ChronalCurveOn B c 0 b ∧ c 0 = z ∧ ∀ t ∈ Ioc 0 b, c t ∈ A := by
  obtain ⟨r, hr⟩ := hI z
  obtain ⟨c, hc, rfl, rfl⟩ := (hC ⊤ le_rfl z r).2.1 (Precausality.mem_Iplus_singleton.1 hr)
  have hcont : ContinuousWithinAt c (Icc 0 1) 0 := CurveOn.continuousOn C.isRelFamily_lt hc 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhdsWithin_iff.1 (hcont (B.isOpen.mem_nhds hz))
  have hb : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
  have hmem : ∀ t ∈ Icc 0 (min (ε / 2) 1), c t ∈ B := fun t ht => hεB ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2.trans (min_le_left _ _)], ht.1, ht.2.trans (min_le_right _ _)⟩
  refine ⟨c, _, hb, CurveOn.restrict hc le_rfl (min_le_right _ _) le_top hmem, rfl, fun t ht => ?_⟩
  by_contra h
  exact notMem_noPast_of_lt (hc.lt_of_lt le_rfl ht.1 (ht.2.trans (min_le_right _ _))) (hAB _ (hmem t ⟨ht.1.le, ht.2⟩) h)

/-- A chronal relation of `B` from a point of `A` is one of `A`. -/
theorem lt_of_lt_of_noPast (hC : C.CausallyArcConnected) (hA : A ≤ B) (hAB : ∀ x ∈ B, x ∉ A → x ∈ C.noPast) (hx : x ∈ A)
    (h : C.lt B x y) : C.lt A x y := by
  obtain ⟨c, hc, rfl, rfl⟩ := (hC B le_top x y).2.1 h
  refine (hC A le_top _ _).2.2 ⟨c, CurveOn.restrict hc le_rfl le_rfl hA fun t ht => ?_, rfl, rfl⟩
  rcases ht.1.eq_or_lt with rfl | h0
  · exact hx
  · by_contra hn
    exact notMem_noPast_of_lt (C.lt_mono le_top (hc.lt_of_lt le_rfl h0 ht.2)) (hAB _ (hc.mem t ht) hn)

/-- **The descent, from global hyperbolicity** (`lem:descente_BTZ` of arXiv 1605.05530): `A` globally hyperbolic. -/
theorem mem_of_le_of_globallyHyperbolicOn [T2Space M] (hC : C.CausallyArcConnected) (hP : C.PushUp)
    (hI : ∀ x, (C.Iplus ⊤ {x}).Nonempty) (hA : A ≤ B) (hAB : ∀ x ∈ B, x ∉ A → x ∈ C.noPast) (hG : C.GloballyHyperbolicOn A)
    (hx : x ∈ A) (hxy : C.le B x y) : y ∈ A := by
  by_contra hy
  obtain ⟨d, b, hb, hd, rfl, hdA, hdb, -⟩ := exists_first_exit hC hx hy hxy
  obtain ⟨c, e, he, hc, hc0, hcA⟩ := exists_chronal_curve hC hI hAB (hd.mem b ⟨hb.le, le_rfl⟩)
  have hK := (hG.2 (d 0) (c e)).isClosed
  have hmem : ∀ t ∈ Ico 0 b, d t ∈ C.diamond A (d 0) (c e) := fun t ht => by
    refine mem_diamond.2 ⟨(show C.CausalCurveOn A d 0 t from CurveOn.restrict hd le_rfl ht.2.le hA fun s hs =>
      hdA s ⟨hs.1, hs.2.trans_lt ht.2⟩).le_of_le le_rfl ht.1 le_rfl, ?_⟩
    refine C.le_of_lt (lt_of_lt_of_noPast hC hA hAB (hdA t ht) ?_)
    exact (pushUp_iff.1 hP B).2 (hd.le_of_le ht.1 ht.2.le le_rfl) (hc0 ▸ hc.lt_of_lt le_rfl he le_rfl)
  have hlim : Tendsto d (𝓝[Ico 0 b] b) (𝓝 (d b)) :=
    ((CurveOn.continuousOn C.isRelFamily_le hd) b ⟨hb.le, le_rfl⟩).mono_left (nhdsWithin_mono _ Ico_subset_Icc_self)
  haveI : (𝓝[Ico 0 b] b).NeBot := by
    rw [nhdsWithin_Ico_eq_nhdsLT hb]; infer_instance
  exact hdb (C.le_mem_left (mem_diamond.1 (hK.mem_of_tendsto hlim (eventually_nhdsWithin_of_forall hmem))).2)

/-- **The descent, from a Cauchy surface** of `A`; `A` is not asked to be globally hyperbolic. -/
theorem mem_of_le_of_isCauchySurfaceOn [T2Space M] [SecondCountableTopology M] (hC : C.CausallyArcConnected) (hP : C.PushUp)
    (hI : ∀ x, (C.Iplus ⊤ {x}).Nonempty) (hcaus : C.IsCausal) (hA : A ≤ B) (hAB : ∀ x ∈ B, x ∉ A → x ∈ C.noPast)
    (hS : C.IsCauchySurfaceOn A S) (hx : x ∈ A) (hxy : C.le B x y) : y ∈ A := by
  by_contra hy
  have hanti : ∀ ⦃x y : M⦄, C.le A x y → C.le A y x → x = y := fun _ _ h1 h2 => hcaus (C.le_mono le_top h1) (C.le_mono le_top h2)
  obtain ⟨d, b, hb, hd, rfl, hdA, hdb, -⟩ := exists_first_exit hC hx hy hxy
  obtain ⟨c, e, he, hc, hc0, hcA⟩ := exists_chronal_curve hC hI hAB (hd.mem b ⟨hb.le, le_rfl⟩)
  obtain ⟨s, hs, t, ht, hst⟩ := exists_mem_of_leave_past hC hanti hS hb (CurveOn.mono_opens C.isRelFamily_le hd le_top) hdA hdb
  obtain ⟨s', hs', t', ht', hst'⟩ := exists_mem_of_leave hC hanti hS he
    (CurveOn.mono_opens C.isRelFamily_le hc.causalCurveOn le_top) hcA (hc0 ▸ hdb)
  have h1 : C.le B s (d b) := C.le_trans (C.le_mono hA hst) (hd.le_of_le ht.1 ht.2.le le_rfl)
  have h2 : C.lt B (d b) s' :=
    (pushUp_iff.1 hP B).1 (hc0 ▸ hc.lt_of_lt le_rfl ht'.1 ht'.2) (C.le_mono hA hst')
  have h3 : s = s' := hS.eq_of_le_of_t1_secondCountable (hC.mono le_top) hs hs'
    (C.le_of_lt (lt_of_lt_of_noPast hC hA hAB (C.le_mem_left hst) ((pushUp_iff.1 hP B).2 h1 h2)))
  subst h3
  exact hdb (hcaus (C.le_mono le_top h1) (C.le_mono le_top (C.le_of_lt h2)) ▸ C.le_mem_left hst)

end Causality

end Causal
