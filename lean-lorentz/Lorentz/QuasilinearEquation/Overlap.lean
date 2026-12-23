import Lorentz.QuasilinearFrontier.Metric
import Lorentz.QuasilinearEquation.Data

/-!
# Two solutions that agree on an open set have there the same causality

Programme target T-loc-quasilinear-equation (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, Remark 4.67, `:914–916`.

> If we fix a choice of normal of the initial data hypersurface $S$ and stipulate that it is future directed in $U_1$ as well as in
> $U_2$, then it follows in particular that a point $x \in U_1 \cap U_2$, which lies to the future of $S$ in $U_1$, also lies to the
> future of $S$ in $U_2$. Similarly for the past.

* `Quasilinear.SameOrientationAt`: a common future timelike vector at a point. It is a criterion for
  `Lorentz.TimeOrientation.SameFutureOn`, which compares the orienting fields on a set: `sameOrientationAt_iff_sameFutureOn` at one point,
  `sameFutureOn_of_sameOrientationAt` on a whole `W`, from one point of each component.
* `Quasilinear.ambientCausality_iff_of_eqOn`: **for any `g`**, `u₁ = u₂` on `W` and the orientations equal at one point of each
  component of `W`: the same `≤` and `≪` on the open subsets of `W`. `followsSolution`: `Causal.Causality.FollowsSolution`.
* `Quasilinear.ers_remark_4_67_orientation_of_sameOrientationAt`: the second part of Remark 4.67, `hfollow` no longer a hypothesis.

## Hypothesis checklist

| paper | here |
|---|---|
| a normal of `S`, future-directed in `U₁` and in `U₂` | ⚠ weakened: one vector at one point of `U₁ ∩ U₂`, timelike and future-directed for both |
| `U₁ ∩ U₂` connected (Remark 4.67) | ✓ carried; in `followsSolution`, one point for each component |
| `u₁`, `u₂` smooth solutions, GHDs | ⚠ weakened: as in `Quasilinear.ers_remark_4_67_orientation`; the equation is not used |
| Steps 1–5 of Theorem 4.64 | ⚠ named: `hlocal`, `hstay`, `hstep` |

## SCOPE (disclosed)

* The orientation part is stated for `g(u, du)` on a vector space, not for two metrics on a manifold.
* The relations of two metrics are compared by `Lorentz.TimeOrientation.ambientCausality_le_of_cones` and `_lt_of_cones`
  (`Lorentz.QuasilinearFrontier.Metric`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Relation Filter
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

/-! ### Two timelike vectors in one cone -/

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : E →L[ℝ] E →L[ℝ] ℝ}

/-- `T`, `T'` timelike in one cone of `B`: a causal vector in the future of `T` is in that of `T'`. -/
theorem IsLorentzForm.neg_of_same_cone (hB : IsLorentzForm B) {T T' v : E} (hT : B T T < 0) (hT' : B T' T' < 0)
    (h : B T T' < 0) (hv : v ≠ 0) (hvv : B v v ≤ 0) (h1 : B T v < 0) : B T' v < 0 := by
  by_contra hn
  have hT'v : B T' v ≠ 0 := fun h0 ↦ absurd (hB.pos_of_orthogonal hT' h0 hv) (not_lt.2 hvv)
  have hpos : 0 < B T' v := lt_of_le_of_ne (not_lt.1 hn) (Ne.symm hT'v)
  set a := B T' v with ha
  set b := -B T v with hb
  have hb0 : 0 < b := neg_pos.2 h1
  have hu : B (a • T + b • T') (a • T + b • T') < 0 := by
    have e : B (a • T + b • T') (a • T + b • T') = a ^ 2 * B T T + 2 * (a * b) * B T T' + b ^ 2 * B T' T' := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hB.symm T' T]
      ring
    rw [e]
    nlinarith [mul_neg_of_pos_of_neg (pow_pos hpos 2) hT, mul_neg_of_pos_of_neg (pow_pos hb0 2) hT',
      mul_neg_of_pos_of_neg (mul_pos hpos hb0) h]
  have ho : B (a • T + b • T') v = 0 := by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, ← ha]
    rw [hb]; ring
  exact absurd (hB.pos_of_orthogonal hu ho hv) (not_lt.2 hvv)

end Linear

namespace Quasilinear

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {u₁ u₂ : V → ℝ} {U₁ U₂ W : Opens V}
  {h₁ : IsHyperbolicOn g u₁ U₁} {h₂ : IsHyperbolicOn g u₂ U₂} (σ₁ : TimeOrientation (metric h₁))
  (σ₂ : TimeOrientation (metric h₂))

/-- **The time orientations `σ₁` of `g(u₁, du₁)` and `σ₂` of `g(u₂, du₂)` agree at `x`**: one vector is timelike and
future-directed for both. -/
def SameOrientationAt (x : V) : Prop :=
  ∃ (hx₁ : x ∈ U₁) (hx₂ : x ∈ U₂) (n : V), σ₁.IsFutureTimelike (x := ⟨x, hx₁⟩) n ∧
    σ₂.IsFutureTimelike (x := ⟨x, hx₂⟩) n

/-- **The link with `TimeOrientation.SameFutureOn`**: at a point of `U₁ ∩ U₂` where the metrics are equal, one vector is timelike and
future-directed for both iff the two orienting fields are in one cone. -/
theorem sameOrientationAt_iff_sameFutureOn {x : V} (hx₁ : x ∈ U₁) (hx₂ : x ∈ U₂) (he : field g u₁ x = field g u₂ x) :
    SameOrientationAt σ₁ σ₂ x ↔ σ₁.SameFutureOn σ₂ {x} := by
  have hB : IsLorentzForm (field g u₁ x) := h₁.lorentz x hx₁
  have t₁ : field g u₁ x (σ₁.field ⟨x, hx₁⟩ : V) (σ₁.field ⟨x, hx₁⟩ : V) < 0 := σ₁.timelike ⟨x, hx₁⟩
  have t₂ : field g u₁ x (σ₂.field ⟨x, hx₂⟩ : V) (σ₂.field ⟨x, hx₂⟩ : V) < 0 := by
    rw [he]; exact σ₂.timelike ⟨x, hx₂⟩
  constructor
  · rintro ⟨_, _, n, hn₁, hn₂⟩ y _ _ rfl
    have a1 : field g u₁ y n n < 0 := hn₁.1
    have a2 : field g u₁ y (σ₁.field ⟨y, hx₁⟩ : V) n < 0 := hn₁.2
    have a3 : field g u₂ y (σ₂.field ⟨y, hx₂⟩ : V) n < 0 := hn₂.2
    rw [← he] at a3
    exact hB.neg_of_same_cone a1 t₁ (by rwa [hB.symm]) (fun h ↦ by rw [h] at t₂; simp at t₂) t₂.le (by rwa [hB.symm])
  · intro h
    have h0 : field g u₁ x (σ₁.field ⟨x, hx₁⟩ : V) (σ₂.field ⟨x, hx₂⟩ : V) < 0 := h x hx₁ hx₂ rfl
    refine ⟨hx₁, hx₂, σ₁.field ⟨x, hx₁⟩, σ₁.isFutureTimelike_field _, ?_, ?_⟩
    · change field g u₂ x _ _ < 0
      rw [← he]; exact t₁
    · change field g u₂ x (σ₂.field ⟨x, hx₂⟩ : V) (σ₁.field ⟨x, hx₁⟩ : V) < 0
      rw [← he, hB.symm]; exact h0

/-- `field σ₂` is in the future cone of `σ₁` on `W`, by connectedness from one point of each component. -/
theorem field_neg_of_sameOrientationAt (hW₁ : W ≤ U₁) (hW₂ : W ≤ U₂) (hu : EqOn u₁ u₂ W)
    (ho : ∀ x ∈ W, ∃ y ∈ connectedComponentIn (W : Set V) x, SameOrientationAt σ₁ σ₂ y) (x : V) (hx : x ∈ W) :
    field g u₁ x (σ₁.field ⟨x, hW₁ hx⟩ : V) (σ₂.field ⟨x, hW₂ hx⟩ : V) < 0 := by
  have hB : ∀ y : W, IsLorentzForm (field g u₁ y) := fun y ↦ h₁.lorentz y (hW₁ y.2)
  have hf := field_eqOn (g := g) hu
  have t₁ : ∀ y : W, field g u₁ y (σ₁.field ⟨y, hW₁ y.2⟩ : V) (σ₁.field ⟨y, hW₁ y.2⟩ : V) < 0 :=
    fun y ↦ σ₁.timelike ⟨y, hW₁ y.2⟩
  have t₂ : ∀ y : W, field g u₁ y (σ₂.field ⟨y, hW₂ y.2⟩ : V) (σ₂.field ⟨y, hW₂ y.2⟩ : V) < 0 := fun y ↦ by
    rw [hf y.2]; exact σ₂.timelike ⟨y, hW₂ y.2⟩
  let s : W → ℝ := fun y ↦ field g u₁ y (σ₁.field ⟨y, hW₁ y.2⟩ : V) (σ₂.field ⟨y, hW₂ y.2⟩ : V)
  have hs : Continuous s := by
    have c0 : Continuous fun y : W ↦ field g u₁ y :=
      continuousOn_iff_continuous_restrict.1 (h₁.continuousOn.mono hW₁)
    have c1 : Continuous fun y : W ↦ (σ₁.field ⟨y, hW₁ y.2⟩ : V) :=
      σ₁.continuous_field_opens_model.comp (by fun_prop)
    have c2 : Continuous fun y : W ↦ (σ₂.field ⟨y, hW₂ y.2⟩ : V) :=
      σ₂.continuous_field_opens_model.comp (by fun_prop)
    exact (c0.clm_apply c1).clm_apply c2
  have hne : ∀ y : W, s y ≠ 0 := fun y h0 ↦ (t₂ y).not_gt ((hB y).pos_of_orthogonal (t₁ y) h0 fun h ↦ by
    have := t₂ y
    rw [h] at this
    simp at this)
  obtain ⟨y, hy, hy₁, hy₂, n, hn₁, hn₂⟩ := ho x hx
  rw [connectedComponentIn_eq_image hx] at hy
  obtain ⟨y, hyC, rfl⟩ := hy
  have hsy : s y < 0 := by
    have a1 : field g u₁ y n n < 0 := hn₁.1
    have a2 : field g u₁ y (σ₁.field ⟨y, hy₁⟩ : V) n < 0 := hn₁.2
    have a3 : field g u₂ y (σ₂.field ⟨y, hy₂⟩ : V) n < 0 := hn₂.2
    rw [← hf y.2] at a3
    exact (hB y).neg_of_same_cone a1 (t₁ y) (by rwa [(hB y).symm]) (fun h ↦ by
      have := t₂ y
      rw [h] at this
      simp at this) (t₂ y).le (by rwa [(hB y).symm])
  by_contra hsx
  obtain ⟨z, -, hz⟩ := isPreconnected_connectedComponent.intermediate_value hyC
    (mem_connectedComponent (x := (⟨x, hx⟩ : W))) hs.continuousOn ⟨hsy.le, not_lt.1 hsx⟩
  exact hne z hz

/-- The same in the notion of `Lorentz.QuasilinearFrontier`: the time orientations agree on `W` when they agree at one point of each of its
components. -/
theorem sameFutureOn_of_sameOrientationAt (hW₁ : W ≤ U₁) (hW₂ : W ≤ U₂) (hu : EqOn u₁ u₂ W)
    (ho : ∀ x ∈ W, ∃ y ∈ connectedComponentIn (W : Set V) x, SameOrientationAt σ₁ σ₂ y) : σ₁.SameFutureOn σ₂ W :=
  fun x _ _ hx ↦ field_neg_of_sameOrientationAt σ₁ σ₂ hW₁ hW₂ hu ho x hx

/-- **The metric follows the solution, for any `g`** (Remark 4.67, second part; `Causal.CausalityFollows` for one
pair): `u₁ = u₂` on `W ⊆ U₁ ∩ U₂`, and the time orientations agree at one point of each connected component of `W`. Then
the causalities of `g(u₁, du₁)` and `g(u₂, du₂)` have the same `≤` and `≪` on every open subset of `W`. -/
theorem ambientCausality_iff_of_eqOn (hW₁ : W ≤ U₁) (hW₂ : W ≤ U₂) (hu : EqOn u₁ u₂ W)
    (ho : ∀ x ∈ W, ∃ y ∈ connectedComponentIn (W : Set V) x, SameOrientationAt σ₁ σ₂ y) {O : Opens V} (hO : O ≤ W)
    (x y : V) :
    (σ₁.ambientCausality.le O x y ↔ σ₂.ambientCausality.le O x y) ∧
      (σ₁.ambientCausality.lt O x y ↔ σ₂.ambientCausality.lt O x y) := by
  have hf := field_eqOn (g := g) hu
  have hs := field_neg_of_sameOrientationAt σ₁ σ₂ hW₁ hW₂ hu ho
  have t₁ : ∀ y (hy : y ∈ W), field g u₁ y (σ₁.field ⟨y, hW₁ hy⟩ : V) (σ₁.field ⟨y, hW₁ hy⟩ : V) < 0 :=
    fun y hy ↦ σ₁.timelike ⟨y, hW₁ hy⟩
  have t₂ : ∀ y (hy : y ∈ W), field g u₁ y (σ₂.field ⟨y, hW₂ hy⟩ : V) (σ₂.field ⟨y, hW₂ hy⟩ : V) < 0 := fun y hy ↦ by
    rw [hf hy]; exact σ₂.timelike ⟨y, hW₂ hy⟩
  have hB : ∀ y ∈ W, IsLorentzForm (field g u₁ y) := fun y hy ↦ h₁.lorentz y (hW₁ hy)
  have c₁ : ∀ z (hz : z ∈ W) (v : V), v ≠ 0 → field g u₁ z v v ≤ 0 →
      (field g u₁ z (σ₁.field ⟨z, hW₁ hz⟩ : V) v < 0 ↔ field g u₂ z (σ₂.field ⟨z, hW₂ hz⟩ : V) v < 0) :=
    fun z hz v h0 h1 ↦ by
      rw [← hf hz]
      exact ⟨(hB z hz).neg_of_same_cone (t₁ z hz) (t₂ z hz) (hs z hz) h0 h1,
        (hB z hz).neg_of_same_cone (t₂ z hz) (t₁ z hz) (by rw [(hB z hz).symm]; exact hs z hz) h0 h1⟩
  have n0 : ∀ z (v : V), field g u₁ z v v < 0 → v ≠ 0 := fun z v h h0 ↦ by rw [h0] at h; simp at h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact TimeOrientation.ambientCausality_le_of_cones (hO.trans hW₁) (hO.trans hW₂) fun z _ _ hz v h ↦ ⟨⟨h.1.1, by
      change field g u₂ z v v ≤ 0; rw [← hf (hO hz)]; exact h.1.2⟩, (c₁ z (hO hz) v h.1.1 h.1.2).1 h.2⟩
  · refine TimeOrientation.ambientCausality_le_of_cones (hO.trans hW₂) (hO.trans hW₁) fun z _ _ hz v h ↦ ?_
    have e : field g u₁ z v v ≤ 0 := by rw [hf (hO hz)]; exact h.1.2
    exact ⟨⟨h.1.1, e⟩, (c₁ z (hO hz) v h.1.1 e).2 h.2⟩
  · refine TimeOrientation.ambientCausality_lt_of_cones (hO.trans hW₁) (hO.trans hW₂) fun z _ _ hz v h ↦ ?_
    have e : field g u₁ z v v < 0 := h.1
    exact ⟨by change field g u₂ z v v < 0; rw [← hf (hO hz)]; exact e, (c₁ z (hO hz) v (n0 z v e) e.le).1 h.2⟩
  · refine TimeOrientation.ambientCausality_lt_of_cones (hO.trans hW₂) (hO.trans hW₁) fun z _ _ hz v h ↦ ?_
    have e : field g u₁ z v v < 0 := by rw [hf (hO hz)]; exact h.1
    exact ⟨e, (c₁ z (hO hz) v (n0 z v e) e.le).2 h.2⟩

/-- **`Causal.Causality.FollowsSolution` on the overlap**, the hypothesis `hfollow` of
`Quasilinear.ers_remark_4_67_orientation`. -/
theorem followsSolution (ho : ∀ x ∈ U₁ ⊓ U₂, ∃ y ∈ connectedComponentIn ((U₁ ⊓ U₂ : Opens V) : Set V) x,
      SameOrientationAt σ₁ σ₂ y) :
    Causal.Causality.FollowsSolution σ₁.ambientCausality σ₂.ambientCausality (fun O : Opens V ↦ EqOn u₁ u₂ O)
      (U₁ ⊓ U₂) := fun hu x y h ↦
  (ambientCausality_iff_of_eqOn σ₁ σ₂ inf_le_left inf_le_right hu ho le_rfl x y).1.1 h

/-- **ERS Remark 4.67, second part, `hfollow` discharged** (`ghd_02_19.tex:915`): `U₁ ∩ U₂` connected, the time
orientations agree at one point of it. The paper fixes a normal of `S` and stipulates that it is future-directed in both;
one point of `S` is enough. The three edge hypotheses are kept. -/
theorem ers_remark_4_67_orientation_of_sameOrientationAt [FiniteDimensional ℝ V] {S : Set V}
    (hg : ContDiff ℝ 1 (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2)) (hu₁ : ContDiffOn ℝ 2 u₁ U₁)
    (hG : σ₁.causality.GloballyHyperbolic) (hS₁ : σ₁.causality.IsCauchySurface (Subtype.val ⁻¹' S))
    (hconn : IsPreconnected ((U₁ ⊓ U₂ : Opens V) : Set V)) {p : V} (hp : SameOrientationAt σ₁ σ₂ p)
    (hlocal : ∃ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O)
    (hstay : ∀ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O →
      σ₁.ambientCausality.FrontierStaysIn U₁ S O ((U₁ ⊓ U₂ : Opens V) : Set V))
    (hstep : ∀ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O →
      σ₁.ambientCausality.SliceRestart U₁ S O ((U₁ ⊓ U₂ : Opens V) : Set V) (fun _ ↦ ∃ O',
        σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O' ∧ O < O')) :
    ∀ x ∈ U₁ ⊓ U₂, (x ∈ σ₁.ambientCausality.Jplus U₁ S → x ∈ σ₂.ambientCausality.Jplus U₂ S) ∧
      (x ∈ σ₁.ambientCausality.Jminus U₁ S → x ∈ σ₂.ambientCausality.Jminus U₂ S) :=
  ers_remark_4_67_orientation σ₁ hg hu₁ hG hS₁ hconn hlocal hstay hstep
    (followsSolution σ₁ σ₂ fun _ hx ↦ ⟨p, hconn.subset_connectedComponentIn hx subset_rfl ⟨hp.choose, hp.choose_spec.choose⟩, hp⟩)

end Quasilinear

end Lorentz
