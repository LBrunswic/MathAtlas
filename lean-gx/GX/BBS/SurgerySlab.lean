import GX.BBS.SurgerySlice
import GX.BBS.ClosedDiscs
import GX.Lorentz.SliceHomotopy
import GX.Lorentz.HSTriangle

/-!
# The slab of the surgery backwards (BBS § 7.2): `M'` and the spacetime without interaction are surfaces `× ℝ`, and `M'` is a retract of `M̂`

Research target `T-bbs-s7-example-slab` (`roadmap/roadmap.toml`), a step towards `bbsprop:example` (`papers/bbs/legacy/labeled/colI_v1.tex` l.3062–3071, proof l.3073–3089). No label is marked here: `bbsprop:example` is marked in `GX/BBS/SurgeryEvery.lean`, under DEC-353, for every `M̂`, a small `M'` and no slice; this file has `M'` between two closed surfaces of `M̂`, and needs a slice. `l.` is a line of that file. 0 `sorry`, standard axioms only.

> Take an open deformation retract $M'\subset M$ with spacelike boundary such that $\partial_\pm C\subset\partial M'$. […] In this way we get a spacetime $\hat M$ homeomorphic to $\Sigma\times\mathbb R$ with an interaction point modelled on $e(\Sigma)$. We say that $\hat M$ is obtained by a surgery on $M'$. (l.3053–3059)
>
> Then a subset of $M$ is obtained by a surgery on a spacetime without interaction. (l.3069–3070)
>
> Taking the retract $M'$ of $\hat M$ such that $\partial_\pm C_0$ is in the boundary of $M'$ […] Clearly the surgery on $M^0$ of $C_0$ produces $M'$. (l.3084–3088)

## Main declarations

* **`example_slab`**, the theorem, a slice `S₀` through the interaction being given: one spacetime `M⁰ ≃ₜ S₀ × ℝ` without interaction, and in every neighbourhood of `p₀`, for all small `δ < R`, a cylindrical `C₀` and an open `M' ⊇ C₀` of `M̂`, `≃ₜ S₀ × ℝ`, obtained by the surgery from a slab `N₀ ≃ₜ S₀ × ℝ` of `M⁰`; the frontier of `M'` is two disjoint space-like surfaces `≃ₜ S₀` which contain the closed caps of `C₀`; if `S₀ → M̂` is a homotopy equivalence, the closure of `M'` is a strong deformation retract of `M̂`, and `M'` a weak one. In `M⁰`, `N₀` is so without this hypothesis, and what is cut out of it is `I⁺(p) ∪ I⁻(p)`.
* `isSurgery_cones_eq`: in `IsSurgery` the open cones of `p` in `C` are `I⁺(p) ∪ I⁻(p)`, for the curves of all of `N`.
* `IsSlabPair`: the clauses on `C₀`, `M'`, `C`, `N₀` and their slices.
* **`exists_total`**: the surgery does not change the topology. For a star-shaped `C₀` and a tube `C`, `N ≃ₜ M'`, by `Ψ⁻¹` off the open cones.
* `IsStar.exists_isConeChange`, `IsConeChange.exists_extend`: the light cone of `p₀` below `C₀`, embedded by `Φ` in that of `p`, extends to the closed cones, the caps going to the caps; and from smaller cones to larger ones. `exists_extension`, `exists_extension_layer`: the same for a solid cone, a cylinder.
* `exists_cores`: `GX.SurgerySlice.exists_matched` with the shape and the slices of `C₀`. `exists_flat_slab`: a slab with its slices flat beyond the light cone, and nothing above the caps. `exists_restrict`: `IsSurgery` on smaller open sets. `exists_smooth_flat_homotopic`: the flat slice is homotopic to the given one. `smoothClausesAt_image`.
* **Instance** `instance_slab`: a true collision, every `θ ∈ ]0, 2π[`, all the hypotheses, and the part of the conclusion on `M̂`, with `S = ℂ`.

## The proof

*The cones.* The closure of `ℍ²±(Σ)` is a closed disc (`GX.CollaredDisc.closure_hypPart`), so the closed cone of `p₀` under a cap is a solid cone, as that of `p` is; `Φ` identifies the sides, and a homeomorphism of the side of a solid cone extends along the segments from the centre of the top.
*The slab.* `S₀` is carried to `N` without interaction (`GX.SurgerySlice`), made flat and smooth, and `N₀` is between two push-offs. A point of the closed cones of `p` in `N₀` is under the caps: a time-like curve goes from the flat part of `S₊`, a little beyond the light cone, to any point of the cone above the cap, and `S₊` is achronal. So `N₀` comes back to `M̂`, by `Ψ⁻¹` and the change of the cones. Near the caps the frontier is a slice of `C₀`, elsewhere the image of `S±`: smoothness is local. `M⁰` is a first slab, and the construction is made again in it.
*The retraction.* The coordinates `S'' × ℝ` of a slab larger than `N₀` in `M⁰` come to `M̂` by a homeomorphism that extends the one of `N₀`; then `GX.SliceHomotopy.slab_iff`. In `M⁰` nothing is asked: `M⁰` is itself a slab, and the middle slice of `N₀` is homotopic to its own, which is included in it by a homotopy equivalence (`GX.SliceHomotopy.exists_hequiv_level`). The slice moves in `N` by tracks and by a straight homotopy in a ball.

## Hypothesis checklist

| the paper, the target | here |
|---|---|
| `M̂`, `p₀`, `Σ`, `φ` (l.3064–3069) | ✓ as in `GX.SurgeryExample.example_surgery` |
| « homeomorphic to `S × ℝ` » (l.3064–3065) | ⚠ not asked, not used; the `S` of the conclusion is `S₀` (DEC-292) |
| (not printed) a space-like slice through `p₀` | ⚠ added: `GX.SurgerySlice.IsInteractionSlice` |
| (not printed) `M̂` second countable | ⚠ added |
| « open deformation retract $M'\subset M$ » (l.3053), `M` without interaction | ✓ `N₀` in `M⁰`, in the form of DEC-291: the closure strong, `N₀` weak; no hypothesis |
| « $M'\setminus(I^+(p)\cup I^-(p))$ » (l.3056) | ✓ `I^±(p)` of record in `M⁰` |
| « the retract $M'$ of $\hat M$ » (l.3084, in the proof) | ⚠ the same for `M'` in `M̂`, if `S₀ → M̂` is a homotopy equivalence (not printed) |
| « spacelike boundary », `∂±C₀ ⊆ ∂M'` | ✓ `frontier_eq`, `smooth`, `caps` (closed caps) |
| `C₀`, `C` cylindrical | ✓ `C` in `M⁰`, `C₀` in `e(Σ)` (DEC-331) |
| `M'`, `M⁰` surfaces `× ℝ` | ✓ |

## SCOPE (disclosed)

* **(a) The slice `S₀` is not printed**, nor that `M̂` is second countable, which by hand follows from `M̂ ≃ₜ S × ℝ`, `S` a surface; the statement of record of `bbsprop:example` has the slab and not the slice (DEC-353, `GX.SurgeryEvery.example_every`, a small `M'`). The `S` of the conclusion is the type of `S₀`; that it is the `S` of `M̂ ≃ₜ S × ℝ` (l.3064–3065) is not said, `M̂` not determining `S`; by hand it is so if `S` is compact and `S₀ → M̂` a homotopy equivalence.
* **(b) `C₀` is not said to be cylindrical in `M̂`**: `M̂` has no relation of record at `p₀`. That no other point of `S±′` is in the future or past of `p₀` in `M̂` is not claimed, nor that `S±′` are acausal in `M̂`.
* **(c) `M'` is not said to contain `S₀`**, but by construction it contains a slice through `p₀` close to it; this is not in the statement.
* **(d) `M⁰` may have other singular lines** (l.3087 says « only one »), and is a part of the spacetime that `example_slice` gives; `C` is cylindrical in `M⁰`, not in `N₀`, where its caps are missing.
* **(e)** Without the homotopy equivalence the retraction of `M̂` is not claimed; `GX.SliceHomotopy.well_instance` shows, without interaction, that it may fail.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin, through the strict imports (DEC-33). The proofs of `exists_smooth_flat_homotopic` and `exists_cylinders_with_collar` are copies of `GX.AcausalSlice.exists_smooth_flat_of_isSided` and `GX.SmoothSlices.exists_cylinders_of_flat`, with one conclusion more.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Metric
open scoped NNReal

namespace GX.SurgerySlab

/-! ## 1. A homeomorphism of the side of a solid cone extends to the solid cone -/

section Join

/-- The solid cone `{‖v‖ ≤ s ≤ 1}`, of vertex `(0, 0)`, top `{s = 1}` and side `{‖v‖ = s}`. -/
def solidCone : Set (ℝ × ℂ) := {P | ‖P.2‖ ≤ P.1 ∧ P.1 ≤ 1}

/-- The parameter of a point on the segment from the centre `(1, 0)` of the top to the side. -/
def joinLen (P : ℝ × ℂ) : ℝ := 1 - P.1 + ‖P.2‖

/-- A map `f` of the unit disc, read on the side of the solid cone by `v ↦ (‖v‖, v)`, extended along the segments from the centre of the top. -/
def joinExt (f : ℂ → ℂ) (P : ℝ × ℂ) : ℝ × ℂ :=
  (1 - joinLen P * (1 - ‖f ((joinLen P)⁻¹ • P.2)‖), joinLen P • f ((joinLen P)⁻¹ • P.2))

theorem continuous_joinLen : Continuous joinLen := by unfold joinLen; fun_prop

theorem joinLen_mem {P : ℝ × ℂ} (hP : P ∈ solidCone) : 0 ≤ joinLen P ∧ joinLen P ≤ 1 ∧ ‖P.2‖ ≤ joinLen P := by
  obtain ⟨h1, h2⟩ := hP
  unfold joinLen
  exact ⟨by linarith [norm_nonneg P.2], by linarith, by linarith⟩

theorem inv_smul_mem {P : ℝ × ℂ} (hP : P ∈ solidCone) : (joinLen P)⁻¹ • P.2 ∈ closedBall (0 : ℂ) 1 := by
  obtain ⟨h0, h1, h2⟩ := joinLen_mem hP
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h0]
  rcases h0.eq_or_lt with h | h
  · rw [← h]; simp
  · rw [inv_mul_le_iff₀ h, mul_one]; exact h2

variable {f g : ℂ → ℂ}

theorem norm_joinExt_snd {P : ℝ × ℂ} (hP : P ∈ solidCone) : ‖(joinExt f P).2‖ = joinLen P * ‖f ((joinLen P)⁻¹ • P.2)‖ := by
  rw [joinExt, norm_smul, Real.norm_of_nonneg (joinLen_mem hP).1]

theorem joinLen_joinExt {P : ℝ × ℂ} (hP : P ∈ solidCone) : joinLen (joinExt f P) = joinLen P := by
  rw [joinLen, norm_joinExt_snd hP, joinExt]; ring

theorem joinExt_mem (hf : MapsTo f (closedBall 0 1) (closedBall 0 1)) {P : ℝ × ℂ} (hP : P ∈ solidCone) : joinExt f P ∈ solidCone := by
  obtain ⟨h0, h1, h2⟩ := joinLen_mem hP
  have h3 := mem_closedBall_zero_iff.1 (hf (inv_smul_mem hP))
  refine ⟨?_, ?_⟩
  · rw [norm_joinExt_snd hP, joinExt]; nlinarith
  · rw [joinExt]; nlinarith

theorem joinExt_comp (hgf : ∀ v ∈ closedBall (0 : ℂ) 1, g (f v) = v) {P : ℝ × ℂ} (hP : P ∈ solidCone) :
    joinExt g (joinExt f P) = P := by
  have h1 := joinLen_joinExt (f := f) hP
  obtain ⟨h0, -, h2⟩ := joinLen_mem hP
  rw [joinExt, h1]
  rcases h0.eq_or_lt with h | h
  · have h3 : P.2 = 0 := norm_le_zero_iff.1 (h2.trans h.symm.le)
    have h4 : P.1 = 1 := by have : (0 : ℝ) = 1 - P.1 + ‖P.2‖ := h; rw [h3, norm_zero] at this; linarith
    rw [← h]; exact Prod.ext (by simp [h4]) (by simp [h3])
  · have h3 : (joinLen P)⁻¹ • (joinExt f P).2 = f ((joinLen P)⁻¹ • P.2) := by rw [joinExt, smul_smul, inv_mul_cancel₀ h.ne', one_smul]
    rw [h3, hgf _ (inv_smul_mem hP), norm_smul, norm_inv, Real.norm_of_nonneg h0, smul_smul, mul_inv_cancel₀ h.ne', one_smul]
    refine Prod.ext ?_ rfl
    show 1 - joinLen P * (1 - (joinLen P)⁻¹ * ‖P.2‖) = P.1
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ h.ne', joinLen]; ring

theorem continuousOn_joinExt (hf : MapsTo f (closedBall 0 1) (closedBall 0 1)) (hc : ContinuousOn f (closedBall 0 1)) : ContinuousOn (joinExt f) solidCone := by
  intro P hP
  rcases (joinLen_mem hP).1.eq_or_lt with h | h
  · -- the centre of the top
    have e : joinExt f P = (1, 0) := by rw [joinExt, ← h]; simp
    have hz : Tendsto joinLen (𝓝[solidCone] P) (𝓝 0) := by
      have := continuous_joinLen.continuousAt (x := P)
      rw [ContinuousAt, ← h] at this; exact this.mono_left nhdsWithin_le_nhds
    have hb : ∀ᶠ Q in 𝓝[solidCone] P, ‖(joinExt f Q).1 - 1‖ ≤ joinLen Q ∧ ‖(joinExt f Q).2‖ ≤ joinLen Q := by
      filter_upwards [self_mem_nhdsWithin] with Q hQ
      have h0 := (joinLen_mem hQ).1
      have h3 := mem_closedBall_zero_iff.1 (hf (inv_smul_mem hQ))
      have h4 := norm_nonneg (f ((joinLen Q)⁻¹ • Q.2))
      refine ⟨?_, ?_⟩
      · rw [Real.norm_eq_abs, joinExt, abs_le]; constructor <;> nlinarith
      · rw [norm_joinExt_snd hQ]; nlinarith
    rw [ContinuousWithinAt, e]
    refine Tendsto.prodMk_nhds ?_ ?_
    · have := squeeze_zero_norm' (hb.mono fun _ k => k.1) hz
      exact (by simpa using this.add_const 1 : Tendsto (fun Q => (joinExt f Q).1) (𝓝[solidCone] P) (𝓝 1))
    · exact squeeze_zero_norm' (hb.mono fun _ k => k.2) hz
  · have h1 : ContinuousWithinAt (fun Q : ℝ × ℂ => f ((joinLen Q)⁻¹ • Q.2)) solidCone P := by
      refine ContinuousWithinAt.comp (t := closedBall 0 1) (hc _ (inv_smul_mem hP)) ?_ fun Q hQ => inv_smul_mem hQ
      exact ((continuous_joinLen.continuousAt.inv₀ h.ne').smul continuous_snd.continuousAt).continuousWithinAt
    have h2 := continuous_joinLen.continuousWithinAt (s := solidCone) (x := P)
    exact (continuousWithinAt_const.sub (h2.mul (continuousWithinAt_const.sub h1.norm))).prodMk (h2.smul h1)

/-- The top is kept if the unit circle is. -/
theorem joinExt_fst_eq_one_iff (hf : ∀ v ∈ closedBall (0 : ℂ) 1, ‖f v‖ = 1 ↔ ‖v‖ = 1) {P : ℝ × ℂ} (hP : P ∈ solidCone) : (joinExt f P).1 = 1 ↔ P.1 = 1 := by
  obtain ⟨h0, -, h2⟩ := joinLen_mem hP
  have e1 : (joinExt f P).1 = 1 ↔ joinLen P = 0 ∨ ‖f ((joinLen P)⁻¹ • P.2)‖ = 1 := by
    rw [joinExt, sub_eq_self, mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ))]
  rw [e1, hf _ (inv_smul_mem hP), norm_smul, norm_inv, Real.norm_of_nonneg h0]
  rcases h0.eq_or_lt with h | h
  · refine iff_of_true (Or.inl h.symm) ?_
    have : ‖P.2‖ ≤ 0 := h2.trans h.symm.le
    have h3 : (0 : ℝ) = 1 - P.1 + ‖P.2‖ := h
    linarith [norm_nonneg P.2, hP.2]
  · rw [or_iff_right h.ne', inv_mul_eq_one₀ h.ne', joinLen]
    constructor <;> intro k <;> linarith

/-- On the side `joinExt f` is `f`. -/
theorem joinExt_side {v : ℂ} : joinExt f (‖v‖, v) = (‖f v‖, f v) := by
  have : joinLen (‖v‖, v) = 1 := by simp [joinLen]
  rw [joinExt, this]; simp

/-- **An embedding of the side of a solid cone extends to the solid cone.** `K` is compact and is a solid cone by `κ`; `π` is an embedding of the solid cone in a Hausdorff space `P`; `Φ` an embedding of the side of `K` in `P`, onto the side of `π`, by which the circle at the top corresponds to the circle at the top.
Then `Φ` extends to an embedding `E` of `K`, onto the image of `π`, by which the tops correspond. -/
theorem exists_extension {K P : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace P] [T2Space P] {κ : K → ℝ × ℂ} (hκ : Continuous κ) (hκi : Function.Injective κ) (hκr : range κ = solidCone)
    {π : ℝ × ℂ → P} (hπ : ContinuousOn π solidCone) (hπi : InjOn π solidCone) {Φ : {k : K // ‖(κ k).2‖ = (κ k).1} → P} (hΦ : Continuous Φ) (hΦi : Function.Injective Φ)
    (hΦr : range Φ = π '' {Q | ‖Q.2‖ = Q.1 ∧ Q.1 ≤ 1}) (htop : ∀ k : {k : K // ‖(κ k).2‖ = (κ k).1}, (κ k).1 = 1 ↔ Φ k ∈ π '' {Q | Q ∈ solidCone ∧ Q.1 = 1}) :
    ∃ E : K → P, Continuous E ∧ Function.Injective E ∧ range E = π '' solidCone ∧ (∀ k : {k : K // ‖(κ k).2‖ = (κ k).1}, E k = Φ k) ∧ ∀ k, (κ k).1 = 1 ↔ E k ∈ π '' {Q | Q ∈ solidCone ∧ Q.1 = 1} := by
  have hKm : ∀ k, κ k ∈ solidCone := fun k => hκr ▸ mem_range_self k
  have hside : ∀ v ∈ closedBall (0 : ℂ) 1, ((‖v‖, v) : ℝ × ℂ) ∈ solidCone := fun v hv => ⟨le_rfl, mem_closedBall_zero_iff.1 hv⟩
  haveI : CompactSpace {k : K // ‖(κ k).2‖ = (κ k).1} := isCompact_iff_compactSpace.1 (isClosed_eq (by fun_prop) (by fun_prop)).isCompact
  -- the side of `K` is a disc
  let α₀ : {k : K // ‖(κ k).2‖ = (κ k).1} ≃ closedBall (0 : ℂ) 1 := Equiv.ofBijective (fun k => ⟨(κ k).2, by rw [mem_closedBall_zero_iff, k.2]; exact (hKm k).2⟩) ⟨fun k k' h => by
      have h1 : (κ k).2 = (κ k').2 := congrArg Subtype.val h
      exact Subtype.ext (hκi (Prod.ext (by rw [← k.2, ← k'.2, h1]) h1)), fun v => by
      obtain ⟨k, hk⟩ : ((‖(v : ℂ)‖, (v : ℂ)) : ℝ × ℂ) ∈ range κ := by rw [hκr]; exact hside v v.2
      exact ⟨⟨k, by rw [hk]⟩, Subtype.ext (by show (κ k).2 = v; rw [hk])⟩⟩
  have hαc : Continuous α₀ := Continuous.subtype_mk (by fun_prop) _
  let α := hαc.homeoOfEquivCompactToT2
  have hα : ∀ k, (α k : ℂ) = (κ k).2 := fun _ => rfl
  -- and so is the side of `π`
  let β₀ : closedBall (0 : ℂ) 1 ≃ range Φ := Equiv.ofBijective (fun v => ⟨π (‖(v : ℂ)‖, v), by rw [hΦr]; exact ⟨_, ⟨rfl, mem_closedBall_zero_iff.1 v.2⟩, rfl⟩⟩) ⟨fun v v' h => by
      exact Subtype.ext (congrArg Prod.snd (hπi (hside v v.2) (hside v' v'.2) (congrArg Subtype.val h))), fun w => by
      obtain ⟨Q, ⟨h1, h2⟩, h3⟩ : (w : P) ∈ π '' {Q | ‖Q.2‖ = Q.1 ∧ Q.1 ≤ 1} := hΦr ▸ w.2
      refine ⟨⟨Q.2, by rw [mem_closedBall_zero_iff, h1]; exact h2⟩, Subtype.ext ?_⟩
      show π (‖Q.2‖, Q.2) = w
      rw [h1]; exact h3⟩
  have hβc : Continuous β₀ := Continuous.subtype_mk (hπ.comp_continuous (by fun_prop) fun v : closedBall (0 : ℂ) 1 => hside v v.2) _
  let β := hβc.homeoOfEquivCompactToT2
  have hβ : ∀ v, (β v : P) = π (‖(v : ℂ)‖, v) := fun _ => rfl
  let γ : {k : K // ‖(κ k).2‖ = (κ k).1} ≃ₜ range Φ := (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective Φ hΦi) (hΦ.subtype_mk _))
  have hγ : ∀ k, (γ k : P) = Φ k := fun _ => rfl
  let F : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 := α.symm.trans (γ.trans β.symm)
  have hF : ∀ k, π (‖(F (α k) : ℂ)‖, F (α k)) = Φ k := fun k => by
    rw [← hβ, ← hγ]; simp [F]
  classical
  let f : ℂ → ℂ := fun v => if h : v ∈ closedBall (0 : ℂ) 1 then F ⟨v, h⟩ else 0
  let f' : ℂ → ℂ := fun v => if h : v ∈ closedBall (0 : ℂ) 1 then F.symm ⟨v, h⟩ else 0
  have ef : ∀ v (h : v ∈ closedBall (0 : ℂ) 1), f v = F ⟨v, h⟩ := fun v h => dif_pos h
  have ef' : ∀ v (h : v ∈ closedBall (0 : ℂ) 1), f' v = F.symm ⟨v, h⟩ := fun v h => dif_pos h
  have mf : MapsTo f (closedBall 0 1) (closedBall 0 1) := fun v h => by rw [ef v h]; exact (F _).2
  have mf' : MapsTo f' (closedBall 0 1) (closedBall 0 1) := fun v h => by rw [ef' v h]; exact (F.symm _).2
  have cf : ContinuousOn f (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_restrict]
    convert continuous_subtype_val.comp F.continuous using 1
    funext v; exact ef v v.2
  have i1 : ∀ v ∈ closedBall (0 : ℂ) 1, f' (f v) = v := fun v h => by
    rw [ef v h, ef' _ (F ⟨v, h⟩).2]; simp
  have i2 : ∀ v ∈ closedBall (0 : ℂ) 1, f (f' v) = v := fun v h => by
    rw [ef' v h, ef _ (F.symm ⟨v, h⟩).2]; simp
  have hs : ∀ k : {k : K // ‖(κ k).2‖ = (κ k).1}, κ k = (‖(κ k).2‖, (κ k).2) := fun k => Prod.ext k.2.symm rfl
  have hfk : ∀ k : {k : K // ‖(κ k).2‖ = (κ k).1}, π (joinExt f (κ k)) = Φ k := fun k => by
    rw [hs k, joinExt_side, ← hα, ef _ (α k).2]; exact hF k
  have hn : ∀ v ∈ closedBall (0 : ℂ) 1, ‖f v‖ = 1 ↔ ‖v‖ = 1 := fun v hv => by
    obtain ⟨k, hk⟩ := α.surjective ⟨v, hv⟩
    have hk : (κ k).2 = v := congrArg Subtype.val hk
    have h1 := hfk k
    rw [hs k, joinExt_side, hk] at h1
    have h2 := htop k
    rw [← k.2, hk, ← h1] at h2
    rw [h2]
    constructor
    · intro h; exact ⟨_, ⟨hside _ (mf hv), h⟩, rfl⟩
    · rintro ⟨Q, ⟨h3, h4⟩, h5⟩
      rw [hπi h3 (hside _ (mf hv)) h5] at h4; exact h4
  refine ⟨fun k => π (joinExt f (κ k)), ?_, ?_, ?_, hfk, fun k => ?_⟩
  · exact (hπ.comp (continuousOn_joinExt mf cf) fun Q hQ => joinExt_mem mf hQ).comp_continuous hκ hKm
  · intro k k' h
    have h1 := hπi (joinExt_mem mf (hKm k)) (joinExt_mem mf (hKm k')) h
    have h2 := congrArg (joinExt f') h1
    rw [joinExt_comp i1 (hKm k), joinExt_comp i1 (hKm k')] at h2
    exact hκi h2
  · ext w
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨_, joinExt_mem mf (hKm k), rfl⟩
    · rintro ⟨Q, hQ, rfl⟩
      obtain ⟨k, hk⟩ : joinExt f' Q ∈ range κ := by rw [hκr]; exact joinExt_mem mf' hQ
      exact ⟨k, by show π (joinExt f (κ k)) = _; rw [hk, joinExt_comp i2 hQ]⟩
  · rw [← joinExt_fst_eq_one_iff hn (hKm k)]
    constructor
    · intro h; exact ⟨_, ⟨joinExt_mem mf (hKm k), h⟩, rfl⟩
    · rintro ⟨Q, ⟨h3, h4⟩, h5⟩
      rw [hπi h3 (joinExt_mem mf (hKm k)) h5] at h4; exact h4

end Join

/-! ## 2. The closed cones of the vertex of `e(Σ)`, below the caps, and those of a point of a particle -/

section Cones

open GX.SingularChartStructure GX.SurgeryKey GX.AnnulusIso GX.SphHemiCone GX.EndsProjective GX.SurgeryExample GX.ParticleChart GX.SurgerySlice
open GX.AnnulusNormalForm (leafSign)

universe v

variable {S : Type v} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {x : Susp S} {θ : ℝ} {t₀ δ : ℝ}

theorem leafSign_cases (b : Bool) : leafSign b = 1 ∨ leafSign b = -1 := by cases b <;> simp [leafSign]

/-- On a sphere as in the key lemma `ℍ²_b(Σ) ∪ ∂ℍ²_b(Σ)` is the closure of `ℍ²_b(Σ)`. -/
theorem causPart_eq_closure (hA : IsRegularSphere B.toSingular) (b : Bool) : B.causPart b = closure (B.toSingular.hypPart b) := by
  refine Subset.antisymm (union_subset subset_closure fun σ hσ => bdPart_subset_closure hA (bdPart_subset_photonPart _ b hσ) hσ) ?_
  have ho : ∀ b, IsOpen (B.toSingular.hypPart b) := fun b => B.toSingular.isOpen_hypPart b
  obtain ⟨T, Hm, Hp, Cm, Cp, hP⟩ := hA.exists_picture
  have hf : frontier (B.toSingular.hypPart b) ⊆ B.toSingular.photonPart := by
    rw [hP.photons, ← B.toSingular.sUnion_hypRegions]
    cases b
    · rw [hP.past, sUnion_singleton, hP.frontier_past]; exact subset_union_left
    · rw [hP.future, sUnion_singleton, hP.frontier_future]; exact subset_union_right
  intro σ hσ
  by_cases h1 : σ ∈ B.toSingular.hypPart b
  · exact Or.inl h1
  have h2 := hf (by rw [(ho b).frontier_eq]; exact ⟨hσ, h1⟩)
  obtain ⟨b', hb'⟩ := PhotonSides.exists_mem_bdPart hA.surface h2
  by_cases hbb : b' = b
  · exact Or.inr (hbb ▸ hb')
  obtain ⟨V, hV, hd⟩ := PhotonSides.exists_nhds_disjoint_hypPart hb'
  obtain ⟨y, k1, k2⟩ := mem_closure_iff_nhds.1 hσ V hV
  have : b = !b' := by cases b <;> cases b' <;> simp_all
  exact absurd (this ▸ k2) (disjoint_left.1 hd k1)

/-- The photons of `closure ℍ²_b(Σ)` are its frontier. -/
theorem mem_frontier_iff (hA : IsRegularSphere B.toSingular) {b : Bool} {σ : S} (hσ : σ ∈ closure (B.toSingular.hypPart b)) :
    σ ∈ frontier (B.toSingular.hypPart b) ↔ σ ∈ B.toSingular.photonPart := by
  rw [(B.toSingular.isOpen_hypPart b).frontier_eq]
  constructor
  · rintro ⟨-, h⟩
    rw [← causPart_eq_closure hA] at hσ
    exact bdPart_subset_photonPart _ b (hσ.resolve_left h)
  · exact fun h => ⟨hσ, fun k => h (Or.inl (by cases b; exacts [Or.inr k, Or.inl k]))⟩

theorem closedCones_iff (hB : IsLiftedSingularHSSurface S B) (hx : x ∈ (Susp.O : Set (Susp S))) {z : Susp S} : z ∈ closedCones B ↔ ∃ b, z ∈ B.causHull b := by
  constructor
  · intro hz
    rcases (mem_closedCones_iff hB hx).1 hz with k | k
    · exact ⟨true, B.ownCausalFuture_subset hB _ hx k⟩
    · exact ⟨false, B.ownCausalPast_subset hB _ hx k⟩
  · rintro ⟨b, hz⟩ k; exact notMem_causHull B k b hz

/-- The closed cone of sign `b` of the vertex, below the height `ρ₀`. -/
def coneBelow (B : LiftedSingularHSStructure S) (ρ₀ : S → ℝ≥0) (b : Bool) : Set (Susp S) := {z | z ∈ B.causHull b ∧ z.r ≤ ρ₀ z.dir}

/-- The two closed cones of sign `b` meet at the vertex only. -/
theorem mem_O_of_mem_causHull {z : Susp S} {b b' : Bool} (h : z ∈ B.causHull b) (h' : z ∈ B.causHull b') (hne : b ≠ b') : z ∈ (Susp.O : Set (Susp S)) := by
  by_contra hO
  have j1 := (LiftedSingularHSStructure.mem_suspCone_iff.1 (h.resolve_left hO)).2
  have j2 := (LiftedSingularHSStructure.mem_suspCone_iff.1 (h'.resolve_left hO)).2
  have hp : ∀ {c : Bool} {σ : S}, σ ∈ B.toSingular.hypPart c → σ ∉ B.toSingular.photonPart := fun {c σ} h k => k (Or.inl (by cases c; exacts [Or.inr h, Or.inl h]))
  rcases j1 with j1 | j1 <;> rcases j2 with j2 | j2
  · have hd := disjoint_left.1 B.toSingular.disjoint_hypPart
    cases b <;> cases b'
    exacts [hne rfl, hd j2 j1, hd j1 j2, hne rfl]
  · exact hp j1 (bdPart_subset_photonPart _ _ j2)
  · exact hp j2 (bdPart_subset_photonPart _ _ j1)
  · exact hne (PhotonSides.bdPart_sign_unique (bdPart_subset_photonPart _ _ j1) j1 j2)

/-- **The cones of the surgery are the future and the past of record.** In `N`, the closed cones of `p = ψ⁻¹(t₀, c)` in `C = {|t − t₀| < δ, σ < R}` being closed, `I⁺(p) ∪ I⁻(p)`, for the curves of all of `N`, is the part `{σ < |t − t₀|}` of `C`: a causal curve does not leave a closed cone. -/
theorem isSurgery_cones_eq.{u} [Fact (0 < θ)] {N M' : Type u} [TopologicalSpace N] [TopologicalSpace M'] {A₀ : SingularKStructure (-1) N} {A' : SingularKStructure (-1) M'} {ψ : OpenPartialHomeomorph N (ParticleSpace θ)} {φ : OpenPartialHomeomorph M' (Susp S)}
    {Φ : offFutures B x → ParticleSpace θ} {Ψ : offCones B x φ → N} {R : ℝ} (h : IsSurgery A₀ ψ A' φ B x t₀ Φ Ψ) {C : Causal.Causality N} (hC : C.toPrecausality = A₀.precausality) (hδR : δ < R) (hψ : ψ.target = {w | |w.1 - t₀| < δ ∧ rad w.2 < R}) :
    ψ.source ∩ ψ ⁻¹' particleCones θ t₀ = C.Iplus ⊤ {ψ.symm (t₀, apex)} ∪ C.Iminus ⊤ {ψ.symm (t₀, apex)} := by
  obtain ⟨cF, cP⟩ := isClosed_half h
  have hpt := h.mem
  have hr : rad (apex : SphHemiCone θ) = 0 := dist_self _
  have pF : ψ.symm (t₀, apex) ∈ ψ.source ∩ ψ ⁻¹' {w | rad w.2 ≤ w.1 - t₀} := ⟨ψ.map_target hpt, by rw [mem_preimage, ψ.right_inv hpt]; show rad _ ≤ _; rw [hr, sub_self]⟩
  have pP : ψ.symm (t₀, apex) ∈ ψ.source ∩ ψ ⁻¹' {w | rad w.2 ≤ t₀ - w.1} := ⟨ψ.map_target hpt, by rw [mem_preimage, ψ.right_inv hpt]; show rad _ ≤ _; rw [hr, sub_self]⟩
  have F1 : ∀ y, C.lt ⊤ (ψ.symm (t₀, apex)) y → y ∈ ψ.source ∩ ψ ⁻¹' {w | rad w.2 ≤ w.1 - t₀} := fun y hy => by
    have up : ∀ z, Relation.TransGen (CurveJoin (A₀.IsCurve (KLt (-1))) (⊤ : Opens N)) (ψ.symm (t₀, apex)) z → z ∈ ψ.source ∩ ψ ⁻¹' {w | rad w.2 ≤ w.1 - t₀} := fun z k => by
      induction k with
      | single k => obtain ⟨γ, hγ, -, e, rfl⟩ := k; exact future_trap h.iso cF (hγ.mono fun _ _ => KLt.kle) le_rfl zero_le_one le_rfl (by rw [e]; exact pF)
      | tail _ k ih => obtain ⟨γ, hγ, -, rfl, rfl⟩ := k; exact future_trap h.iso cF (hγ.mono fun _ _ => KLt.kle) le_rfl zero_le_one le_rfl ih
    exact up y ((lt_iff_of_toPrecausality hC ⊤ _ _).1 hy)
  have P1 : ∀ y, C.lt ⊤ y (ψ.symm (t₀, apex)) → y ∈ ψ.source ∩ ψ ⁻¹' {w | rad w.2 ≤ t₀ - w.1} := fun y hy => by
    have dn : ∀ z, Relation.TransGen (CurveJoin (A₀.IsCurve (KLt (-1))) (⊤ : Opens N)) z (ψ.symm (t₀, apex)) → z ∈ ψ.source ∩ ψ ⁻¹' {w | rad w.2 ≤ t₀ - w.1} := fun z k => by
      induction k using Relation.TransGen.head_induction_on with
      | single k => obtain ⟨γ, hγ, -, rfl, e⟩ := k; exact past_trap h.iso cP (hγ.mono fun _ _ => KLt.kle) le_rfl zero_le_one le_rfl (by rw [e]; exact pP)
      | head k _ ih => obtain ⟨γ, hγ, -, rfl, rfl⟩ := k; exact past_trap h.iso cP (hγ.mono fun _ _ => KLt.kle) le_rfl zero_le_one le_rfl ih
    exact dn y ((lt_iff_of_toPrecausality hC ⊤ _ _).1 hy)
  -- a point of an open set of `C` can be moved a little in time
  have move : ∀ y ∈ ψ.source, ∀ I : Set N, IsOpen I → y ∈ I → ∀ s : ℝ, ∃ ε > 0, ∃ z ∈ I, ψ z = ((ψ y).1 + s * ε, (ψ y).2) := fun y hy I hI hyI s => by
    have hc : ContinuousAt (fun ε : ℝ => (((ψ y).1 + s * ε, (ψ y).2) : ParticleSpace θ)) 0 := by fun_prop
    have h1 : (ψ.symm.source ∩ ψ.symm ⁻¹' I) ∈ 𝓝 (((ψ y).1 + s * 0, (ψ y).2) : ParticleSpace θ) := by
      rw [mul_zero, add_zero]
      exact (ψ.symm.isOpen_inter_preimage hI).mem_nhds ⟨ψ.map_source hy, by show ψ.symm (ψ y) ∈ I; rwa [ψ.left_inv hy]⟩
    have h4 : ∀ᶠ ε in 𝓝 (0 : ℝ), (((ψ y).1 + s * ε, (ψ y).2) : ParticleSpace θ) ∈ ψ.symm.source ∩ ψ.symm ⁻¹' I := hc h1
    obtain ⟨ε, h2, h3⟩ := ((h4.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists
    exact ⟨ε, h3, _, h2.2, ψ.right_inv h2.1⟩
  have hiso := (isStaticChart_of_isIso h.iso).iso C hC
  ext y
  constructor
  · rintro ⟨h1, h2⟩
    have h2 : rad (ψ y).2 < |(ψ y).1 - t₀| := h2
    have h3 : ψ y ∈ {w : ParticleSpace θ | |w.1 - t₀| < δ ∧ rad w.2 < R} := hψ ▸ ψ.map_source h1
    have h3 : |(ψ y).1 - t₀| < δ := h3.1
    -- the segment between `p` and the point stays in `C`
    have rel : ∀ a b : ParticleSpace θ, a ∈ ψ.target → b ∈ ψ.target → a.2 = apex ∨ b.2 = apex → |b.1 - a.1| < δ → dist a.2 b.2 < b.1 - a.1 → C.lt ⊤ (ψ.symm a) (ψ.symm b) := fun a b ha hb hab hgap hd => by
      have hlt : a.1 < b.1 := by linarith [dist_nonneg (x := a.2) (y := b.2)]
      obtain ⟨γ, g0, g1, hγ⟩ := Causal.exists_lipOn_segment hlt
      have hK : dist a.2 b.2 / (b.1 - a.1) < 1 := (div_lt_one (sub_pos.2 hlt)).2 hd
      refine C.lt_mono (le_top : Causal.chartSource ψ ≤ ⊤) ((hiso _ le_rfl _ (ψ.map_target ha) _ (ψ.map_target hb)).2.2 ?_)
      rw [ψ.right_inv ha, ψ.right_inv hb, Causal.staticCausality.lt_iff]
      refine ⟨hlt, _, hK, γ, g0, g1, hγ, fun τ hτ => ?_⟩
      have ha' : |a.1 - t₀| < δ ∧ rad a.2 < R := by have := ha; rwa [hψ] at this
      have hb' : |b.1 - t₀| < δ ∧ rad b.2 < R := by have := hb; rwa [hψ] at this
      rw [abs_of_pos (sub_pos.2 hlt)] at hgap
      have hrad : rad (γ τ) < R := by
        rcases hab with e | e
        · have k := hγ a.1 ⟨le_rfl, hlt.le⟩ τ hτ
          rw [g0, e, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hτ.1)] at k
          have k' : rad (γ τ) ≤ dist a.2 b.2 / (b.1 - a.1) * (τ - a.1) := by rw [e]; exact k
          nlinarith [hτ.1, hτ.2]
        · have k := hγ b.1 ⟨hlt.le, le_rfl⟩ τ hτ
          rw [g1, e, abs_of_nonneg (sub_nonneg.2 hτ.2)] at k
          have k' : rad (γ τ) ≤ dist a.2 b.2 / (b.1 - a.1) * (b.1 - τ) := by rw [e]; exact k
          nlinarith [hτ.1, hτ.2]
      have hτ' : ((τ, γ τ) : ParticleSpace θ) ∈ ψ.target := by
        rw [hψ]; exact ⟨abs_lt.2 ⟨by linarith [hτ.1, (abs_lt.1 ha'.1).1], by linarith [hτ.2, (abs_lt.1 hb'.1).2]⟩, hrad⟩
      exact ⟨ψ.symm (τ, γ τ), ⟨ψ.map_target hτ', ψ.map_target hτ'⟩, ψ.right_inv hτ'⟩
    have ey := ψ.left_inv h1
    rcases le_total 0 ((ψ y).1 - t₀) with k | k
    · rw [abs_of_nonneg k] at h2 h3
      have := rel (t₀, apex) (ψ y) hpt (ψ.map_source h1) (Or.inl rfl) (by show |(ψ y).1 - t₀| < δ; rwa [abs_of_nonneg k]) h2
      rw [ey] at this
      exact Or.inl (by simpa [Causal.Precausality.Iplus] using this)
    · rw [abs_of_nonpos k] at h2 h3
      have := rel (ψ y) (t₀, apex) (ψ.map_source h1) hpt (Or.inr rfl) (by show |t₀ - (ψ y).1| < δ; rw [abs_sub_comm, abs_of_nonpos k]; exact h3) (by show dist (ψ y).2 apex < t₀ - (ψ y).1; rw [dist_comm]; show rad (ψ y).2 < _; linarith)
      rw [ey] at this
      exact Or.inr (by simpa [Causal.Precausality.Iminus] using this)
  · rintro (h1 | h1)
    · have h2 : C.lt ⊤ (ψ.symm (t₀, apex)) y := by simpa [Causal.Precausality.Iplus] using h1
      obtain ⟨k1, k2⟩ := F1 y h2
      obtain ⟨ε, e0, z, z1, z2⟩ := move y k1 _ C.isOpen_Iplus h1 (-1)
      have h3 : rad (ψ z).2 ≤ (ψ z).1 - t₀ := (F1 z (by simpa [Causal.Precausality.Iplus] using z1)).2
      rw [z2] at h3
      have h3 : rad (ψ y).2 ≤ (ψ y).1 + -1 * ε - t₀ := h3
      exact ⟨k1, show rad (ψ y).2 < |(ψ y).1 - t₀| from lt_of_lt_of_le (by linarith) (le_abs_self _)⟩
    · have h2 : C.lt ⊤ y (ψ.symm (t₀, apex)) := by simpa [Causal.Precausality.Iminus] using h1
      obtain ⟨k1, k2⟩ := P1 y h2
      obtain ⟨ε, e0, z, z1, z2⟩ := move y k1 _ C.isOpen_Iminus h1 1
      have h3 : rad (ψ z).2 ≤ t₀ - (ψ z).1 := (P1 z (by simpa [Causal.Precausality.Iminus] using z1)).2
      rw [z2] at h3
      have h3 : rad (ψ y).2 ≤ t₀ - ((ψ y).1 + 1 * ε) := h3
      exact ⟨k1, show rad (ψ y).2 < |(ψ y).1 - t₀| from lt_of_lt_of_le (by linarith) (neg_le_abs _)⟩

/-- **`C₀` is star-shaped, `C₀ = {[q, r], r < ρ₀(q)}`, and corresponds on the light cone to `{|t − t₀| < δ}`**, by an embedding `Φ` as in the key lemma which keeps the future and the past. -/
structure IsStar [Fact (0 < θ)] (B : LiftedSingularHSStructure S) (x : Susp S) (t₀ : ℝ) (Φ : offFutures B x → ParticleSpace θ) (δ : ℝ) (ρ₀ : S → ℝ≥0) : Prop where
  cont : Continuous ρ₀
  pos : ∀ q, 0 < ρ₀ q
  side : ∀ (z : offFutures B x) (b : Bool), (z : Susp S) ∈ B.causHull b → rad (Φ z).2 = leafSign b * ((Φ z).1 - t₀)
  lt_iff : ∀ z : offFutures B x, (z : Susp S) ∈ closedCones B → (|(Φ z).1 - t₀| < δ ↔ (z : Susp S).r < ρ₀ (z : Susp S).dir)

/-! ### The model -/

/-- The solid cone in the closed cone of sign `b` of `p = (t₀, c)`: `(s, v)` is at the time `t₀ ± arctan(s tan δ)`. -/
def coneParam (θ t₀ δ : ℝ) [Fact (0 < θ)] (b : Bool) (P : ℝ × ℂ) : ParticleSpace θ := (t₀ + leafSign b * Real.arctan (P.1 * Real.tan δ), polarHomeo.symm (Real.tan δ • P.2))

variable [hθ0 : Fact (0 < θ)]

theorem coneParam_time (b : Bool) (P : ℝ × ℂ) : leafSign b * ((coneParam θ t₀ δ b P).1 - t₀) = Real.arctan (P.1 * Real.tan δ) := by
  show leafSign b * (t₀ + leafSign b * _ - t₀) = _
  rcases leafSign_cases b with h | h <;> rw [h] <;> ring

theorem rad_eq_arctan (w : SphHemiCone θ) : rad w = Real.arctan ‖polarHomeo w‖ := by
  rw [norm_polarHomeo, Real.arctan_tan (by linarith [rad_nonneg w, Real.pi_pos]) (rad_lt w)]

theorem coneParam_rad (hδ : 0 < Real.tan δ) (b : Bool) (P : ℝ × ℂ) : rad (coneParam θ t₀ δ b P).2 = Real.arctan (Real.tan δ * ‖P.2‖) := by
  rw [rad_eq_arctan]
  show Real.arctan ‖polarHomeo (polarHomeo.symm (Real.tan δ • P.2))‖ = _
  rw [polarHomeo.apply_symm_apply, norm_smul, Real.norm_of_nonneg hδ.le]

theorem continuous_coneParam (b : Bool) : Continuous (coneParam θ t₀ δ b) := by
  unfold coneParam
  exact (continuous_const.add (continuous_const.mul (Real.continuous_arctan.comp (by fun_prop)))).prodMk (polarHomeo.symm.continuous.comp (by fun_prop))

theorem coneParam_injective (hδ : 0 < Real.tan δ) (b : Bool) : Function.Injective (coneParam θ t₀ δ b) := fun P Q h => by
  have h1 : leafSign b * ((coneParam θ t₀ δ b P).1 - t₀) = leafSign b * ((coneParam θ t₀ δ b Q).1 - t₀) := by rw [h]
  rw [coneParam_time, coneParam_time] at h1
  have h2 := polarHomeo.symm.injective (congrArg Prod.snd h : polarHomeo.symm (Real.tan δ • P.2) = polarHomeo.symm (Real.tan δ • Q.2))
  exact Prod.ext (mul_right_cancel₀ hδ.ne' (Real.arctan_injective h1)) (smul_right_injective ℂ hδ.ne' h2)

/-- Every point of the closed cone is a value. -/
theorem exists_coneParam (hδ0 : 0 < δ) (hδ1 : δ < Real.pi / 2) (b : Bool) {w : ParticleSpace θ} (h1 : 0 ≤ leafSign b * (w.1 - t₀)) (h2 : leafSign b * (w.1 - t₀) ≤ δ) : ∃ P : ℝ × ℂ, coneParam θ t₀ δ b P = w := by
  have ht : 0 < Real.tan δ := Real.tan_pos_of_pos_of_lt_pi_div_two hδ0 hδ1
  refine ⟨(Real.tan (leafSign b * (w.1 - t₀)) / Real.tan δ, (Real.tan δ)⁻¹ • polarHomeo w.2), Prod.ext ?_ ?_⟩
  · show t₀ + leafSign b * Real.arctan (_ / Real.tan δ * Real.tan δ) = _
    rw [div_mul_cancel₀ _ ht.ne', Real.arctan_tan (by linarith) (by linarith)]
    rcases leafSign_cases b with h | h <;> rw [h] <;> ring
  · show polarHomeo.symm (Real.tan δ • (Real.tan δ)⁻¹ • polarHomeo w.2) = _
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, polarHomeo.symm_apply_apply]

theorem coneParam_iff (hδ0 : 0 < δ) (hδ1 : δ < Real.pi / 2) (b : Bool) (P : ℝ × ℂ) :
    (rad (coneParam θ t₀ δ b P).2 ≤ leafSign b * ((coneParam θ t₀ δ b P).1 - t₀) ↔ ‖P.2‖ ≤ P.1) ∧ (rad (coneParam θ t₀ δ b P).2 = leafSign b * ((coneParam θ t₀ δ b P).1 - t₀) ↔ ‖P.2‖ = P.1) ∧
      (leafSign b * ((coneParam θ t₀ δ b P).1 - t₀) ≤ δ ↔ P.1 ≤ 1) ∧ (leafSign b * ((coneParam θ t₀ δ b P).1 - t₀) = δ ↔ P.1 = 1) ∧ (leafSign b * ((coneParam θ t₀ δ b P).1 - t₀) < δ ↔ P.1 < 1) := by
  have ht : 0 < Real.tan δ := Real.tan_pos_of_pos_of_lt_pi_div_two hδ0 hδ1
  have hd : δ = Real.arctan (1 * Real.tan δ) := by rw [one_mul, Real.arctan_tan (by linarith) hδ1]
  rw [coneParam_time, coneParam_rad ht, mul_comm (Real.tan δ)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.arctan_strictMono.le_iff_le, mul_le_mul_iff_left₀ ht]
  · rw [Real.arctan_injective.eq_iff, mul_left_inj' ht.ne']
  · conv_lhs => rhs; rw [hd]
    rw [Real.arctan_strictMono.le_iff_le, mul_le_mul_iff_left₀ ht]
  · conv_lhs => rhs; rw [hd]
    rw [Real.arctan_injective.eq_iff, mul_left_inj' ht.ne']
  · conv_lhs => rhs; rw [hd]
    rw [Real.arctan_strictMono.lt_iff_lt, mul_lt_mul_iff_left₀ ht]

/-- The images of the solid cone, of its side and of its top. -/
theorem coneParam_image (hδ0 : 0 < δ) (hδ1 : δ < Real.pi / 2) (b : Bool) :
    coneParam θ t₀ δ b '' solidCone = {w | rad w.2 ≤ leafSign b * (w.1 - t₀) ∧ leafSign b * (w.1 - t₀) ≤ δ} ∧
      coneParam θ t₀ δ b '' {Q | ‖Q.2‖ = Q.1 ∧ Q.1 ≤ 1} = {w | rad w.2 = leafSign b * (w.1 - t₀) ∧ leafSign b * (w.1 - t₀) ≤ δ} ∧
      coneParam θ t₀ δ b '' {Q | Q ∈ solidCone ∧ Q.1 = 1} = {w | rad w.2 ≤ leafSign b * (w.1 - t₀) ∧ leafSign b * (w.1 - t₀) = δ} := by
  have key := fun P => coneParam_iff (θ := θ) (t₀ := t₀) hδ0 hδ1 b P
  refine ⟨?_, ?_, ?_⟩ <;> ext w <;> constructor
  · rintro ⟨P, ⟨h1, h2⟩, rfl⟩; exact ⟨(key P).1.2 h1, (key P).2.2.1.2 h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨P, rfl⟩ := exists_coneParam hδ0 hδ1 b ((rad_nonneg _).trans h1) h2
    exact ⟨P, ⟨(key P).1.1 h1, (key P).2.2.1.1 h2⟩, rfl⟩
  · rintro ⟨P, ⟨h1, h2⟩, rfl⟩; exact ⟨(key P).2.1.2 h1, (key P).2.2.1.2 h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨P, rfl⟩ := exists_coneParam hδ0 hδ1 b (h1 ▸ rad_nonneg _) h2
    exact ⟨P, ⟨(key P).2.1.1 h1, (key P).2.2.1.1 h2⟩, rfl⟩
  · rintro ⟨P, ⟨h1, h2⟩, rfl⟩; exact ⟨(key P).1.2 h1.1, (key P).2.2.2.1.2 h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨P, rfl⟩ := exists_coneParam hδ0 hδ1 b ((rad_nonneg _).trans h1) h2.le
    exact ⟨P, ⟨⟨(key P).1.1 h1, (key P).2.2.1.1 h2.le⟩, (key P).2.2.2.1.1 h2⟩, rfl⟩

/-! ### The cone of `e(Σ)` is a solid cone -/

omit hθ0 in
/-- **The closed cone of sign `b` below `C₀` is a solid cone**: `[q, r] ↦ (r/ρ₀(q), (r/ρ₀(q)) h(q))`, `h` a homeomorphism of the closure of `ℍ²_b(Σ)` onto the closed disc; its side is the light cone, its top the cap. -/
theorem exists_solidCone (hS : IsKeySphere B.toSingular θ) (hx : x ∈ (Susp.O : Set (Susp S))) {ρ₀ : S → ℝ≥0} (hρ : Continuous ρ₀) (h0 : ∀ q, 0 < ρ₀ q) (b : Bool) :
    CompactSpace (coneBelow B ρ₀ b) ∧ ∃ κ : coneBelow B ρ₀ b → ℝ × ℂ, Continuous κ ∧ Function.Injective κ ∧ range κ = solidCone ∧
      (∀ z, ‖(κ z).2‖ = (κ z).1 ↔ (z : Susp S) = x ∨ (z : Susp S).dir ∈ frontier (B.toSingular.hypPart b)) ∧ ∀ z, (κ z).1 = (z : Susp S).r / ρ₀ (z : Susp S).dir := by
  have hA := hS.regular
  haveI : CompactSpace S := hA.sphere.some.symm.compactSpace
  haveI : T2Space S := hA.surface.1.t2Space
  set H := closure (B.toSingular.hypPart b) with hH
  obtain ⟨⟨ψ⟩, h1⟩ := GX.CollaredDisc.closure_hypPart hS b
  obtain ⟨h, -, h2⟩ := h1 ψ
  have hHc : IsCompact H := isClosed_closure.isCompact
  have hne : H.Nonempty := ⟨h.symm ⟨0, by simp⟩, (h.symm _).2⟩
  -- the cone is the image of a compact set
  obtain ⟨m, hm⟩ : ∃ m : ℝ≥0, ∀ q, ρ₀ q ≤ m := by
    obtain ⟨m, hm⟩ := (isCompact_range hρ).bddAbove
    exact ⟨m, fun q => hm (mem_range_self q)⟩
  have hmem : ∀ {q : S} {r : ℝ≥0}, 0 < r → (Susp.mk (q, r) ∈ coneBelow B ρ₀ b ↔ q ∈ H ∧ r ≤ ρ₀ q) := fun {q r} hr => by
    have h3 : Susp.mk (q, r) ∉ (Susp.O : Set (Susp S)) := Susp.notMem_O_iff.2 hr
    rw [coneBelow, mem_setOf_eq, Susp.dir_mk_of_pos hr, LiftedSingularHSStructure.causHull, mem_union, or_iff_right h3, LiftedSingularHSStructure.mem_suspCone_iff, Susp.dir_mk_of_pos hr, causPart_eq_closure hA]
    exact ⟨fun k => ⟨k.1.2, k.2⟩, fun k => ⟨⟨hr, k.1⟩, k.2⟩⟩
  have hO : ∀ {z : Susp S}, z ∈ (Susp.O : Set (Susp S)) → z ∈ coneBelow B ρ₀ b := fun {z} hz => ⟨Or.inl hz, by rw [show z.r = 0 from hz]; exact zero_le⟩
  have himg : coneBelow B ρ₀ b = Susp.mk '' {p : S × ℝ≥0 | p ∈ H ×ˢ Icc 0 m ∧ p.2 ≤ ρ₀ p.1} := by
    ext z
    constructor
    · intro hz
      by_cases hzO : z ∈ (Susp.O : Set (Susp S))
      · obtain ⟨q, hq⟩ := hne
        exact ⟨(q, 0), ⟨⟨hq, ⟨le_rfl, zero_le⟩⟩, zero_le⟩, Susp.eq_of_mem_O rfl hzO⟩
      · have hr := Susp.notMem_O_iff.1 hzO
        rw [← Susp.mk_dir_r z, hmem hr] at hz
        exact ⟨(z.dir, z.r), ⟨⟨hz.1, ⟨zero_le, hz.2.trans (hm _)⟩⟩, hz.2⟩, Susp.mk_dir_r z⟩
    · rintro ⟨⟨q, r⟩, ⟨⟨h3, -⟩, h4⟩, rfl⟩
      rcases eq_zero_or_pos r with rfl | hr
      · exact hO rfl
      · exact (hmem hr).2 ⟨h3, h4⟩
  have hcomp : IsCompact (coneBelow B ρ₀ b) := by
    rw [himg]
    exact ((hHc.prod isCompact_Icc).inter_right (isClosed_le continuous_snd (hρ.comp continuous_fst))).image Susp.continuous_mk
  refine ⟨isCompact_iff_compactSpace.1 hcomp, ?_⟩
  classical
  let j : S → ℂ := fun q => if k : q ∈ H then h ⟨q, k⟩ else 0
  have hj : ∀ q (k : q ∈ H), j q = h ⟨q, k⟩ := fun q k => dif_pos k
  have hj1 : ∀ q, ‖j q‖ ≤ 1 := fun q => by
    by_cases k : q ∈ H
    · rw [hj q k]; exact mem_closedBall_zero_iff.1 (h _).2
    · rw [show j q = 0 from dif_neg k]; simp
  have hjc : ContinuousOn j H := by
    rw [continuousOn_iff_continuous_restrict]
    convert continuous_subtype_val.comp h.continuous using 1
    funext q; exact hj q q.2
  let s : Susp S → ℝ := fun z => (z.r : ℝ) / ρ₀ z.dir
  have hs0 : ∀ z, 0 ≤ s z := fun z => by positivity
  have hs1 : ∀ z ∈ coneBelow B ρ₀ b, s z ≤ 1 := fun z hz => (div_le_one (NNReal.coe_pos.2 (h0 _))).2 (NNReal.coe_le_coe.2 hz.2)
  have hsO : ∀ z ∈ (Susp.O : Set (Susp S)), s z = 0 := fun z hz => by simp [s, show z.r = 0 from hz]
  have hdir : ∀ z ∈ coneBelow B ρ₀ b, z ∉ (Susp.O : Set (Susp S)) → 0 < z.r ∧ z.dir ∈ H := fun z hz hzO => by
    have hr := Susp.notMem_O_iff.1 hzO
    rw [← Susp.mk_dir_r z, hmem hr] at hz
    exact ⟨hr, hz.1⟩
  -- continuity
  obtain ⟨a, ha, ha'⟩ : ∃ a : ℝ≥0, 0 < a ∧ ∀ q, a ≤ ρ₀ q := by
    obtain ⟨q, hq⟩ := hne
    obtain ⟨q₀, -, h3⟩ := isCompact_univ.exists_isMinOn ⟨q, mem_univ q⟩ hρ.continuousOn
    exact ⟨ρ₀ q₀, h0 _, fun q => h3 (mem_univ q)⟩
  have hsc : Continuous s := continuous_iff_continuousAt.2 fun z => by
    by_cases hz : z ∈ (Susp.O : Set (Susp S))
    · rw [ContinuousAt, hsO z hz]
      refine squeeze_zero hs0 (g := fun y => (y.r : ℝ) / a) (fun y => ?_) ?_
      · exact div_le_div_of_nonneg_left (NNReal.coe_nonneg _) (NNReal.coe_pos.2 ha) (NNReal.coe_le_coe.2 (ha' _))
      · have : Continuous fun y : Susp S => (y.r : ℝ) / a := (NNReal.continuous_coe.comp Susp.continuous_r).div_const _
        have h3 := this.tendsto z
        simpa [show z.r = 0 from hz] using h3
    · have hr := Susp.notMem_O_iff.1 hz
      exact (NNReal.continuous_coe.comp Susp.continuous_r).continuousAt.div (NNReal.continuous_coe.continuousAt.comp (hρ.continuousAt.comp (Susp.continuousAt_dir hr))) (NNReal.coe_pos.2 (h0 _)).ne'
  have hκc : ContinuousOn (fun z => (s z, s z • j z.dir)) (coneBelow B ρ₀ b) := by
    refine hsc.continuousOn.prodMk fun z hz => ?_
    by_cases hzO : z ∈ (Susp.O : Set (Susp S))
    · rw [ContinuousWithinAt, hsO z hzO, zero_smul]
      refine (squeeze_zero_norm (a := s) (fun y => ?_) (by simpa [hsO z hzO] using hsc.tendsto z)).mono_left nhdsWithin_le_nhds
      rw [norm_smul, Real.norm_of_nonneg (hs0 y)]
      exact mul_le_of_le_one_right (hs0 y) (hj1 _)
    · obtain ⟨hr, hd⟩ := hdir z hz hzO
      refine hsc.continuousWithinAt.smul ?_
      have hev : ∀ᶠ y in 𝓝[coneBelow B ρ₀ b] z, y.dir ∈ H := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Susp.isOpen_lt_r 0 |>.mem_nhds hr)] with y h3 h4
        exact (hdir y h3 (Susp.notMem_O_iff.2 h4)).2
      exact (hjc _ hd).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(Susp.continuousAt_dir hr).continuousWithinAt, hev⟩)
  have hn : ∀ z, ‖s z • j z.dir‖ = s z * ‖j z.dir‖ := fun z => by rw [norm_smul, Real.norm_of_nonneg (hs0 z)]
  have hspos : ∀ {z : Susp S}, 0 < z.r → 0 < s z := fun {z} hr => div_pos (NNReal.coe_pos.2 hr) (NNReal.coe_pos.2 (h0 _))
  refine ⟨fun z => (s z, s z • j (z : Susp S).dir), continuousOn_iff_continuous_restrict.1 hκc, ?_, ?_, fun z => ?_, fun z => rfl⟩
  · -- injective
    rintro ⟨z, hz⟩ ⟨z', hz'⟩ e
    have e1 : s z = s z' := congrArg Prod.fst e
    have e2 : s z • j z.dir = s z' • j z'.dir := congrArg Prod.snd e
    refine Subtype.ext ?_
    show z = z'
    by_cases hzO : z ∈ (Susp.O : Set (Susp S))
    · refine Susp.eq_of_mem_O hzO ?_
      by_contra hzO'
      have := hspos (hdir z' hz' hzO').1
      rw [← e1, hsO z hzO] at this; exact lt_irrefl _ this
    · obtain ⟨hr, hd⟩ := hdir z hz hzO
      have hp := hspos hr
      have hzO' : z' ∉ (Susp.O : Set (Susp S)) := fun k => by rw [e1, hsO z' k] at hp; exact lt_irrefl _ hp
      obtain ⟨hr', hd'⟩ := hdir z' hz' hzO'
      rw [← e1] at e2
      have e3 : j z.dir = j z'.dir := smul_right_injective ℂ hp.ne' e2
      rw [hj _ hd, hj _ hd'] at e3
      have e4 : z.dir = z'.dir := congrArg Subtype.val (h.injective (Subtype.ext e3))
      have e5 : z.r = z'.r := by
        have : (z.r : ℝ) / ρ₀ z.dir = z'.r / ρ₀ z.dir := by rw [show (z.r : ℝ) / ρ₀ z.dir = s z' from e1]; show (z'.r : ℝ) / _ = _; rw [e4]
        exact NNReal.coe_injective ((div_left_inj' (NNReal.coe_pos.2 (h0 _)).ne').1 this)
      rw [← Susp.mk_dir_r z, ← Susp.mk_dir_r z', e4, e5]
  · ext P
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨?_, hs1 z z.2⟩
      show ‖s z • j (z : Susp S).dir‖ ≤ s z
      rw [hn]; exact mul_le_of_le_one_right (hs0 _) (hj1 _)
    · rintro ⟨h3, h4⟩
      have h5 : 0 ≤ P.1 := (norm_nonneg _).trans h3
      rcases h5.eq_or_lt with h6 | h6
      · refine ⟨⟨x, hO hx⟩, Prod.ext ?_ ?_⟩
        · show s x = _; rw [hsO x hx]; exact h6
        · have : P.2 = 0 := norm_le_zero_iff.1 (h6 ▸ h3)
          show s x • _ = _; rw [hsO x hx, zero_smul, this]
      · have h7 : P.1⁻¹ • P.2 ∈ closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h5, inv_mul_le_iff₀ h6, mul_one]; exact h3
        set q := h.symm ⟨_, h7⟩ with hq
        have hr : 0 < P.1.toNNReal * ρ₀ q := mul_pos (Real.toNNReal_pos.2 h6) (h0 _)
        have hle : P.1.toNNReal * ρ₀ q ≤ ρ₀ q := mul_le_of_le_one_left zero_le (Real.toNNReal_le_one.2 h4)
        have hz := (hmem hr).2 ⟨q.2, hle⟩
        have h8 : s (Susp.mk ((q : S), P.1.toNNReal * ρ₀ q)) = P.1 := by
          show ((P.1.toNNReal * ρ₀ q : ℝ≥0) : ℝ) / ρ₀ (Susp.mk ((q : S), P.1.toNNReal * ρ₀ q)).dir = _
          rw [Susp.dir_mk_of_pos hr, NNReal.coe_mul, Real.coe_toNNReal _ h5, mul_div_cancel_right₀ _ (NNReal.coe_pos.2 (h0 _)).ne']
        refine ⟨⟨_, hz⟩, Prod.ext h8 ?_⟩
        show s _ • j (Susp.mk ((q : S), P.1.toNNReal * ρ₀ q)).dir = _
        rw [h8, Susp.dir_mk_of_pos hr, hj _ q.2, show h ⟨(q : S), q.2⟩ = ⟨_, h7⟩ from h.apply_symm_apply _]
        show P.1 • P.1⁻¹ • P.2 = P.2
        rw [smul_smul, mul_inv_cancel₀ h6.ne', one_smul]
  · -- the side
    show ‖s z • j (z : Susp S).dir‖ = s z ↔ _
    rw [hn]
    by_cases hzO : (z : Susp S) ∈ (Susp.O : Set (Susp S))
    · exact iff_of_true (by rw [hsO _ hzO, zero_mul]) (Or.inl (Susp.eq_of_mem_O hzO hx))
    · obtain ⟨hr, hd⟩ := hdir z z.2 hzO
      rw [or_iff_right (fun k => hzO (by rw [k]; exact hx)), mul_eq_left₀ (hspos hr).ne', hj _ hd]
      exact h2 ⟨_, hd⟩

/-! ### The extension of `Φ` over the closed cones -/

theorem mem_offFutures_iff (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) (hx : x ∈ (Susp.O : Set (Susp S))) {z : Susp S} {b : Bool} (hz : z ∈ B.causHull b) :
    z ∈ offFutures B x ↔ z = x ∨ z.dir ∈ frontier (B.toSingular.hypPart b) := by
  rw [offFutures, B.compl_ownChron_vertex hB hx, mem_insert_iff, LiftedSingularHSStructure.mem_suspCone_iff]
  by_cases hzO : z ∈ (Susp.O : Set (Susp S))
  · exact iff_of_true (Or.inl (Susp.eq_of_mem_O hzO hx)) (Or.inl (Susp.eq_of_mem_O hzO hx))
  have hr := Susp.notMem_O_iff.1 hzO
  have h1 := (LiftedSingularHSStructure.mem_suspCone_iff.1 (hz.resolve_left hzO)).2
  have h2 : z.dir ∉ B.toSingular.dsPart := disjoint_left.1 (B.disjoint_causPart_dsPart b) h1
  rw [mem_frontier_iff hA (causPart_eq_closure hA b ▸ h1), mem_union, or_iff_right h2, and_iff_right hr]

variable {Φ : offFutures B x → ParticleSpace θ} {ρ₀ : S → ℝ≥0}

/-- On the light cone below `C₀` the height is at most `δ`, and is `δ` at the edge of the cap only. -/
theorem IsStar.height_le (h : IsStar B x t₀ Φ δ ρ₀) (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) (hx : x ∈ (Susp.O : Set (Susp S))) (key : IsKeyEmbedding B x t₀ Φ) (hδ0 : 0 < δ) {b : Bool}
    (z : offFutures B x) (hz : (z : Susp S) ∈ coneBelow B ρ₀ b) : leafSign b * ((Φ z).1 - t₀) ≤ δ ∧ (leafSign b * ((Φ z).1 - t₀) = δ ↔ (z : Susp S).r = ρ₀ (z : Susp S).dir) := by
  have e : leafSign b * ((Φ z).1 - t₀) = |(Φ z).1 - t₀| := by
    rw [← ConeSlice.abs_leafSign_mul b, abs_of_nonneg]; rw [← h.side z b hz.1]; exact rad_nonneg _
  have hcl := (closedCones_iff hB hx).2 ⟨b, hz.1⟩
  have hle : |(Φ z).1 - t₀| ≤ δ := by
    by_cases hzO : (z : Susp S) ∈ (Susp.O : Set (Susp S))
    · rw [key.vertex z (Susp.eq_of_mem_O hzO hx), sub_self, abs_zero]; exact hδ0.le
    rcases lt_or_eq_of_le hz.2 with h1 | h1
    · exact ((h.lt_iff z hcl).2 h1).le
    have hr := Susp.notMem_O_iff.1 hzO
    have hd := ((mem_offFutures_iff hB hA hx hz.1).1 z.2).resolve_left fun k => hzO (by rw [k]; exact hx)
    have hq := (LiftedSingularHSStructure.mem_suspCone_iff.1 (hz.1.resolve_left hzO)).2
    -- the ray of `z` is in the light cone
    have hray : ∀ r : ℝ≥0, Susp.mk ((z : Susp S).dir, r) ∈ B.causHull b ∧ Susp.mk ((z : Susp S).dir, r) ∈ offFutures B x := fun r => by
      rcases eq_zero_or_pos r with rfl | hr'
      · have : Susp.mk ((z : Susp S).dir, 0) = x := Susp.eq_of_mem_O rfl hx
        exact ⟨Or.inl rfl, by rw [this]; exact vertex_mem_offFutures hB hx⟩
      · have h2 : Susp.mk ((z : Susp S).dir, r) ∈ B.causHull b := Or.inr (LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨hr', by rw [Susp.dir_mk_of_pos hr']; exact hq⟩)
        exact ⟨h2, (mem_offFutures_iff hB hA hx h2).2 (Or.inr (by rw [Susp.dir_mk_of_pos hr']; exact hd))⟩
    let c : ℝ≥0 → offFutures B x := fun r => ⟨Susp.mk ((z : Susp S).dir, r), (hray r).2⟩
    have hc : Continuous fun r => |(Φ (c r)).1 - t₀| := by
      have : Continuous c := Continuous.subtype_mk (Susp.continuous_mk.comp (by fun_prop)) _
      exact continuous_abs.comp ((continuous_fst.comp (key.emb.embedding.continuous.comp this)).sub continuous_const)
    have hz' : c (ρ₀ (z : Susp S).dir) = z := Subtype.ext (by show Susp.mk _ = _; rw [← h1, Susp.mk_dir_r])
    have h3 : ρ₀ (z : Susp S).dir ∈ closure (Iio (ρ₀ (z : Susp S).dir)) := by
      rw [closure_Iio' (show (Iio (ρ₀ (z : Susp S).dir)).Nonempty from ⟨0, h.pos _⟩)]; exact mem_Iic.2 le_rfl
    have h4 : MapsTo (fun r => |(Φ (c r)).1 - t₀|) (Iio (ρ₀ (z : Susp S).dir)) (Iic δ) := fun r hr' => by
      rcases eq_zero_or_pos r with rfl | hr0
      · show |(Φ (c 0)).1 - t₀| ≤ δ
        rw [key.vertex (c 0) (Susp.eq_of_mem_O rfl hx), sub_self, abs_zero]; exact hδ0.le
      · refine ((h.lt_iff (c r) ((closedCones_iff hB hx).2 ⟨b, (hray r).1⟩)).2 ?_).le
        show r < ρ₀ (Susp.mk ((z : Susp S).dir, r)).dir
        rw [Susp.dir_mk_of_pos hr0]; exact hr'
    have h5 := map_mem_closure hc h3 h4
    rw [isClosed_Iic.closure_eq, hz'] at h5; exact h5
  rw [e]
  refine ⟨hle, ?_⟩
  have h1 := h.lt_iff z hcl
  constructor
  · intro h2; exact le_antisymm hz.2 (not_lt.1 fun k => (h1.2 k).ne h2)
  · intro h2; exact le_antisymm hle (not_lt.1 fun k => (h1.1 k).ne h2)

/-- **`Φ`, on the light cone below `C₀`, extends to the closed cone of sign `b` below `C₀`**, which it embeds onto `{σ ≤ ±(t − t₀) ≤ δ}`, the cap onto the cap. -/
theorem IsStar.exists_half (h : IsStar B x t₀ Φ δ ρ₀) (hB : IsLiftedSingularHSSurface S B) (hS : IsKeySphere B.toSingular θ) (hx : x ∈ (Susp.O : Set (Susp S))) (key : IsKeyEmbedding B x t₀ Φ) (hδ0 : 0 < δ) (hδ1 : δ < Real.pi / 2) (b : Bool) :
    ∃ E : coneBelow B ρ₀ b → ParticleSpace θ, Continuous E ∧ Function.Injective E ∧ range E = {w | rad w.2 ≤ leafSign b * (w.1 - t₀) ∧ leafSign b * (w.1 - t₀) ≤ δ} ∧
      (∀ (z : coneBelow B ρ₀ b) (hz : (z : Susp S) ∈ offFutures B x), E z = Φ ⟨z, hz⟩) ∧ (∀ z : coneBelow B ρ₀ b, leafSign b * ((E z).1 - t₀) = δ ↔ (z : Susp S).r = ρ₀ (z : Susp S).dir) ∧
      ∀ z : coneBelow B ρ₀ b, rad (E z).2 = leafSign b * ((E z).1 - t₀) → (z : Susp S) ∈ offFutures B x := by
  have hA := hS.regular
  have ht : 0 < Real.tan δ := Real.tan_pos_of_pos_of_lt_pi_div_two hδ0 hδ1
  obtain ⟨hK, κ, k1, k2, k3, k4, k5⟩ := exists_solidCone hS hx h.cont h.pos b
  obtain ⟨i1, i2, i3⟩ := coneParam_image (θ := θ) (t₀ := t₀) hδ0 hδ1 b
  have htop : ∀ z, (κ z).1 = 1 ↔ (z : Susp S).r = ρ₀ (z : Susp S).dir := fun z => by
    rw [k5, div_eq_one_iff_eq (NNReal.coe_pos.2 (h.pos _)).ne', NNReal.coe_inj]
  have hoff : ∀ z : coneBelow B ρ₀ b, ‖(κ z).2‖ = (κ z).1 ↔ (z : Susp S) ∈ offFutures B x := fun z => (k4 z).trans (mem_offFutures_iff hB hA hx z.2.1).symm
  let F : {k : coneBelow B ρ₀ b // ‖(κ k).2‖ = (κ k).1} → ParticleSpace θ := fun k => Φ ⟨k, (hoff k).1 k.2⟩
  have hFc : Continuous F := key.emb.embedding.continuous.comp (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)
  have hFi : Function.Injective F := fun k k' e => Subtype.ext (Subtype.ext (congrArg (Subtype.val : offFutures B x → Susp S) (key.emb.embedding.injective e)))
  haveI : CompactSpace {k : coneBelow B ρ₀ b // ‖(κ k).2‖ = (κ k).1} := isCompact_iff_compactSpace.1 (isClosed_eq (by fun_prop) (by fun_prop)).isCompact
  have hFr : range F = coneParam θ t₀ δ b '' {Q | ‖Q.2‖ = Q.1 ∧ Q.1 ≤ 1} := by
    refine Subset.antisymm ?_ ?_
    · rw [i2]
      rintro _ ⟨k, rfl⟩
      exact ⟨h.side _ b k.1.2.1, (h.height_le hB hA hx key hδ0 (b := b) ⟨k, (hoff k).1 k.2⟩ k.1.2).1⟩
    · -- the image is closed, and contains what is under the edge
      have hcl : IsClosed (range F) := (isCompact_range hFc).isClosed
      have hsub : coneParam θ t₀ δ b '' {Q | ‖Q.2‖ = Q.1 ∧ Q.1 < 1} ⊆ range F := by
        rintro _ ⟨Q, ⟨h1, h2⟩, rfl⟩
        set w := coneParam θ t₀ δ b Q with hw
        obtain ⟨c1, c2, c3, c4, c5⟩ := coneParam_iff (θ := θ) (t₀ := t₀) hδ0 hδ1 b Q
        have e1 := c2.2 h1
        have e2 := c5.2 h2
        rw [← hw] at e1 e2
        have e3 : |w.1 - t₀| = leafSign b * (w.1 - t₀) := by rw [← ConeSlice.abs_leafSign_mul b, abs_of_nonneg]; rw [← e1]; exact rad_nonneg _
        obtain ⟨z, hz⟩ : w ∈ range Φ := by
          rw [key.range]; intro k
          have k : rad w.2 < |w.1 - t₀| := k
          rw [e3, e1] at k; exact lt_irrefl _ k
        have hzc : (z : Susp S) ∈ closedCones B := (key.cone z).1 (by rw [hz]; show rad w.2 ≤ |w.1 - t₀|; rw [e3, e1])
        have hzb : (z : Susp S) ∈ B.causHull b := by
          obtain ⟨b', hb'⟩ := (closedCones_iff hB hx).1 hzc
          by_cases hbb : b' = b
          · exact hbb ▸ hb'
          have e4 := h.side z b' hb'
          have e5 : leafSign b' = -leafSign b := by cases b <;> cases b' <;> simp_all [leafSign]
          rw [hz, e5, neg_mul, e1] at e4
          have e6 : leafSign b * (w.1 - t₀) = 0 := by linarith
          have e7 : Φ z = Φ ⟨x, vertex_mem_offFutures hB hx⟩ := by
            rw [key.vertex ⟨x, _⟩ rfl, hz]
            refine Prod.ext ?_ (rad_eq_zero.1 (e1.trans e6))
            have : w.1 - t₀ = 0 := (mul_eq_zero.1 e6).resolve_left (by rcases leafSign_cases b with k | k <;> rw [k] <;> norm_num)
            show w.1 = t₀; linarith
          exact Or.inl (by rw [congrArg Subtype.val (key.emb.embedding.injective e7)]; exact hx)
        have hzr := (h.lt_iff z hzc).1 (by rw [hz, e3]; exact e2)
        exact ⟨⟨⟨z, hzb, hzr.le⟩, (hoff ⟨z, hzb, hzr.le⟩).2 z.2⟩, hz⟩
      rintro _ ⟨Q, ⟨h1, h2⟩, rfl⟩
      rcases h2.lt_or_eq with h2 | h2
      · exact hsub ⟨Q, ⟨h1, h2⟩, rfl⟩
      let c : ℝ → ℝ × ℂ := fun l => l • Q
      have hc : Continuous fun l => coneParam θ t₀ δ b (c l) := (continuous_coneParam b).comp (by fun_prop)
      have h3 : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by rw [closure_Ico zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩
      have h4 := map_mem_closure hc h3 (t := range F) fun l hl => hsub ⟨c l, ⟨by
        show ‖l • Q.2‖ = l * Q.1
        rw [norm_smul, Real.norm_of_nonneg hl.1, h1], by show l * Q.1 < 1; rw [h2, mul_one]; exact hl.2⟩, rfl⟩
      rw [hcl.closure_eq, show c 1 = Q from one_smul _ _] at h4; exact h4
  obtain ⟨E, e1, e2, e3, e4, e5⟩ := exists_extension k1 k2 k3 (continuous_coneParam (θ := θ) (t₀ := t₀) (δ := δ) b).continuousOn (coneParam_injective ht b).injOn hFc hFi hFr fun k => by
    rw [i3, htop, ← (h.height_le hB hA hx key hδ0 (b := b) ⟨k, (hoff k).1 k.2⟩ k.1.2).2]
    exact (and_iff_right (h.side _ b k.1.2.1).le).symm
  have hm : ∀ z, E z ∈ {w : ParticleSpace θ | rad w.2 ≤ leafSign b * (w.1 - t₀) ∧ leafSign b * (w.1 - t₀) ≤ δ} := fun z => by rw [← i1, ← e3]; exact mem_range_self z
  refine ⟨E, e1, e2, e3.trans i1, fun z hz => e4 ⟨z, (hoff z).2 hz⟩, fun z => ?_, fun z hz => ?_⟩
  · rw [← htop, e5, i3]
    exact ⟨fun k => ⟨(hm z).1, k⟩, fun k => k.2⟩
  · have h1 : E z ∈ range F := by rw [hFr, i2]; exact ⟨hz, (hm z).2⟩
    obtain ⟨k, hk⟩ := h1
    have h2 : E k = E z := (e4 k).trans hk
    rw [← hoff, ← e2 h2]; exact k.2

/-- **The change of the closed cones**: `E` is defined on the closed cones of the vertex `x` of `e(Σ)` below `C₀`, and is `Φ` on the light cone; it embeds the cone of sign `b` onto `{σ ≤ ±(t − t₀) ≤ δ}`, the cap onto the cap, `{σ = ±(t − t₀)}` coming from the light cone only. -/
structure IsConeChange (B : LiftedSingularHSStructure S) (x : Susp S) (t₀ : ℝ) (Φ : offFutures B x → ParticleSpace θ) (δ : ℝ) (ρ₀ : S → ℝ≥0) (E : Susp S → ParticleSpace θ) : Prop where
  cont : ContinuousOn E {z | z ∈ closedCones B ∧ z.r ≤ ρ₀ z.dir}
  inj : InjOn E {z | z ∈ closedCones B ∧ z.r ≤ ρ₀ z.dir}
  compact : IsCompact {z : Susp S | z ∈ closedCones B ∧ z.r ≤ ρ₀ z.dir}
  image : ∀ b, E '' coneBelow B ρ₀ b = {w | rad w.2 ≤ leafSign b * (w.1 - t₀) ∧ leafSign b * (w.1 - t₀) ≤ δ}
  ext : ∀ z : offFutures B x, (z : Susp S) ∈ closedCones B → (z : Susp S).r ≤ ρ₀ (z : Susp S).dir → E z = Φ z
  top : ∀ b, ∀ z ∈ coneBelow B ρ₀ b, leafSign b * ((E z).1 - t₀) = δ ↔ z.r = ρ₀ z.dir
  off : ∀ z, z ∈ closedCones B → z.r ≤ ρ₀ z.dir → (E z ∈ particleCones θ t₀ ↔ z ∉ offFutures B x)

/-- **The change of the closed cones exists.** -/
theorem IsStar.exists_isConeChange (h : IsStar B x t₀ Φ δ ρ₀) (hB : IsLiftedSingularHSSurface S B) (hS : IsKeySphere B.toSingular θ) (hx : x ∈ (Susp.O : Set (Susp S))) (key : IsKeyEmbedding B x t₀ Φ) (hδ0 : 0 < δ) (hδ1 : δ < Real.pi / 2) :
    ∃ E, IsConeChange B x t₀ Φ δ ρ₀ E := by
  choose G g1 g2 g3 g4 g5 g6 using h.exists_half hB hS hx key hδ0 hδ1
  have hcomp : ∀ b, IsCompact (coneBelow B ρ₀ b) := fun b => isCompact_iff_compactSpace.2 (exists_solidCone hS hx h.cont h.pos b).1
  haveI : T2Space S := hS.regular.surface.1.t2Space
  classical
  have hU : {z : Susp S | z ∈ closedCones B ∧ z.r ≤ ρ₀ z.dir} = coneBelow B ρ₀ true ∪ coneBelow B ρ₀ false := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨b, hb⟩ := (closedCones_iff hB hx).1 h1
      cases b
      exacts [Or.inr ⟨hb, h2⟩, Or.inl ⟨hb, h2⟩]
    · rintro (h1 | h1) <;> exact ⟨(closedCones_iff hB hx).2 ⟨_, h1.1⟩, h1.2⟩
  let E : Susp S → ParticleSpace θ := fun z => if k : z ∈ coneBelow B ρ₀ true then G true ⟨z, k⟩ else if k : z ∈ coneBelow B ρ₀ false then G false ⟨z, k⟩ else (t₀, apex)
  have hxoff := vertex_mem_offFutures hB hx
  have hG : ∀ b z (k : z ∈ coneBelow B ρ₀ b), E z = G b ⟨z, k⟩ := fun b z k => by
    cases b
    · by_cases k' : z ∈ coneBelow B ρ₀ true
      · obtain rfl : z = x := Susp.eq_of_mem_O (mem_O_of_mem_causHull k'.1 k.1 (by decide)) hx
        rw [show E z = G true ⟨z, k'⟩ from dif_pos k', g4 true ⟨z, k'⟩ hxoff, g4 false ⟨z, k⟩ hxoff]
      · exact (dif_neg k').trans (dif_pos k)
    · exact dif_pos k
  have hGm : ∀ b z (k : z ∈ coneBelow B ρ₀ b), rad (E z).2 ≤ leafSign b * ((E z).1 - t₀) ∧ leafSign b * ((E z).1 - t₀) ≤ δ := fun b z k => by
    have : E z ∈ {w : ParticleSpace θ | rad w.2 ≤ leafSign b * (w.1 - t₀) ∧ leafSign b * (w.1 - t₀) ≤ δ} := by rw [hG b z k, ← g3 b]; exact mem_range_self _
    exact this
  have hsig : ∀ z z', E z = E z' → ∀ b b', z ∈ coneBelow B ρ₀ b → z' ∈ coneBelow B ρ₀ b' → z' ∈ coneBelow B ρ₀ b := fun z z' e b b' k k' => by
    by_cases hbb : b' = b
    · exact hbb ▸ k'
    have h1 := (hGm b z k).1
    have h2 := (hGm b' z' k').1
    have e5 : leafSign b' = -leafSign b := by cases b <;> cases b' <;> simp_all [leafSign]
    rw [← e, e5, neg_mul] at h2
    have h3 := rad_nonneg (E z).2
    have h4 : leafSign b * ((E z).1 - t₀) = 0 := by linarith
    have h5 : (E z).1 - t₀ = 0 := (mul_eq_zero.1 h4).resolve_left (by rcases leafSign_cases b with k | k <;> rw [k] <;> norm_num)
    have h6 : E z' = (t₀, apex) := by rw [← e]; exact Prod.ext (by show _ = t₀; linarith) (rad_eq_zero.1 (by linarith))
    have h7 : G b' ⟨z', k'⟩ = G b' ⟨x, Or.inl hx, by rw [show x.r = 0 from hx]; exact zero_le⟩ := by
      rw [← hG b' z' k', h6, g4 b' ⟨x, _⟩ hxoff, key.vertex _ rfl]
    have h8 : z' = x := congrArg Subtype.val (g2 b' h7)
    rw [h8]; exact ⟨Or.inl hx, by rw [show x.r = 0 from hx]; exact zero_le⟩
  have hb : ∀ {z}, z ∈ closedCones B → z.r ≤ ρ₀ z.dir → ∃ b, z ∈ coneBelow B ρ₀ b := fun {z} h1 h2 => by
    obtain ⟨b, hb⟩ := (closedCones_iff hB hx).1 h1; exact ⟨b, hb, h2⟩
  have hinj : InjOn E {z | z ∈ closedCones B ∧ z.r ≤ ρ₀ z.dir} := by
    rintro z ⟨h1, h2⟩ z' ⟨h1', h2'⟩ e
    obtain ⟨b, k⟩ := hb h1 h2
    obtain ⟨b', k'⟩ := hb h1' h2'
    have k'' := hsig z z' e b b' k k'
    rw [hG b z k, hG b z' k''] at e
    exact congrArg Subtype.val (g2 b e)
  have hext : ∀ z : offFutures B x, (z : Susp S) ∈ closedCones B → (z : Susp S).r ≤ ρ₀ (z : Susp S).dir → E z = Φ z := fun z h1 h2 => by
    obtain ⟨b, k⟩ := hb h1 h2
    rw [hG b z k, g4 b ⟨z, k⟩ z.2]
  have himg : ∀ b, E '' coneBelow B ρ₀ b = {w | rad w.2 ≤ leafSign b * (w.1 - t₀) ∧ leafSign b * (w.1 - t₀) ≤ δ} := fun b => by
    rw [← g3 b]; ext w
    exact ⟨by rintro ⟨z, k, rfl⟩; exact ⟨⟨z, k⟩, (hG b z k).symm⟩, by rintro ⟨z, rfl⟩; exact ⟨z, z.2, hG b z z.2⟩⟩
  refine ⟨E, ?_, hinj, hU ▸ (hcomp true).union (hcomp false), himg, hext, fun b z k => by rw [hG b z k]; exact g5 b ⟨z, k⟩, fun z h1 h2 => ?_⟩
  · rw [hU]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hcomp true).isClosed (hcomp false).isClosed <;> rw [continuousOn_iff_continuous_restrict]
    · convert g1 true using 1; funext z; exact hG true z z.2
    · convert g1 false using 1; funext z; exact hG false z z.2
  · -- the light cone of `p` comes from the light cone of `x`
    obtain ⟨b, k⟩ := hb h1 h2
    obtain ⟨m1, m2⟩ := hGm b z k
    have e3 : |(E z).1 - t₀| = leafSign b * ((E z).1 - t₀) := by rw [← ConeSlice.abs_leafSign_mul b, abs_of_nonneg]; exact (rad_nonneg _).trans m1
    constructor
    · intro h3 h4
      rw [hext ⟨z, h4⟩ h1 h2] at h3
      have : Φ ⟨z, h4⟩ ∈ (particleCones θ t₀)ᶜ := key.range ▸ mem_range_self _
      exact this h3
    · intro h3
      show rad _ < |_|
      rw [e3]
      refine lt_of_le_of_ne m1 fun h4 => h3 ?_
      rw [hG b z k] at h4; exact g6 b ⟨z, k⟩ h4

end Cones

/-! ## 3. The change of topology: none -/

section Change

open GX.SingularChartStructure GX.SurgeryKey GX.AnnulusIso GX.SphHemiCone GX.EndsProjective GX.SurgeryExample GX.ParticleChart GX.SurgerySlice
open GX.AnnulusNormalForm (leafSign)

/-- **Pasting of closed embeddings of two closed sets**: the inverse, a closed embedding `Λ` of the union of the images. -/
theorem exists_pasting {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A D : Set X} (hA : IsClosed A) (hD : IsClosed D) {Ψ : A → Y} (hΨ : IsClosedEmbedding Ψ) {G : X → Y} (hG' : IsClosedEmbedding (D.restrict G))
    (hag : ∀ y : A, (y : X) ∈ D → G y = Ψ y) (hsep : ∀ z ∈ D, G z ∈ range Ψ → z ∈ A) :
    ∃ Λ : (range Ψ ∪ G '' D : Set Y) → X, IsClosedEmbedding Λ ∧ range Λ = A ∪ D ∧ (∀ (y : A) (h : Ψ y ∈ range Ψ ∪ G '' D), Λ ⟨Ψ y, h⟩ = y) ∧ ∀ z ∈ D, ∀ h : G z ∈ range Ψ ∪ G '' D, Λ ⟨G z, h⟩ = z := by
  have hG : ContinuousOn G D := continuousOn_iff_continuous_restrict.2 hG'.continuous
  have hGi : InjOn G D := injOn_iff_injective.2 hG'.injective
  classical
  let F : (A ∪ D : Set X) → Y := fun z => if h : (z : X) ∈ A then Ψ ⟨z, h⟩ else G z
  have F1 : ∀ (z : (A ∪ D : Set X)) (h : (z : X) ∈ A), F z = Ψ ⟨z, h⟩ := fun z h => dif_pos h
  have F2 : ∀ z : (A ∪ D : Set X), (z : X) ∈ D → F z = G z := fun z hz => by
    by_cases h : (z : X) ∈ A
    · rw [F1 z h, hag ⟨z, h⟩ hz]
    · exact dif_neg h
  have hFr : range F = range Ψ ∪ G '' D := by
    ext w
    constructor
    · rintro ⟨z, rfl⟩
      rcases z.2 with h | h
      · rw [F1 z h]; exact Or.inl (mem_range_self _)
      · rw [F2 z h]; exact Or.inr ⟨z, h, rfl⟩
    · rintro (⟨z, rfl⟩ | ⟨z, h, rfl⟩)
      · exact ⟨⟨z, Or.inl z.2⟩, F1 _ z.2⟩
      · exact ⟨⟨z, Or.inr h⟩, F2 _ h⟩
  have hFi : Function.Injective F := fun z z' e => Subtype.ext (by
    by_cases h : (z : X) ∈ A <;> by_cases h' : (z' : X) ∈ A
    · rw [F1 z h, F1 z' h'] at e; exact congrArg (Subtype.val : A → X) (hΨ.injective e)
    · have h2 := z'.2.resolve_left h'
      rw [F1 z h, F2 z' h2] at e; exact absurd (hsep _ h2 (e ▸ mem_range_self _)) h'
    · have h2 := z.2.resolve_left h
      rw [F2 z h2, F1 z' h'] at e; exact absurd (hsep _ h2 (e ▸ mem_range_self _)) h
    · have h1 := z.2.resolve_left h
      have h2 := z'.2.resolve_left h'
      rw [F2 z h1, F2 z' h2] at e; exact hGi h1 h2 e)
  have cA : IsClosed (Subtype.val ⁻¹' A : Set (A ∪ D : Set X)) := hA.preimage continuous_subtype_val
  have cD : IsClosed (Subtype.val ⁻¹' D : Set (A ∪ D : Set X)) := hD.preimage continuous_subtype_val
  have hFc : Continuous F := by
    rw [← continuousOn_univ, show (univ : Set (A ∪ D : Set X)) = Subtype.val ⁻¹' A ∪ Subtype.val ⁻¹' D from (eq_univ_of_forall fun z => z.2).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ cA cD
    · rw [continuousOn_iff_continuous_restrict]
      have : Continuous fun z : (Subtype.val ⁻¹' A : Set (A ∪ D : Set X)) => Ψ ⟨z, z.2⟩ := hΨ.continuous.comp (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)
      convert this using 1; funext z; exact F1 z z.2
    · exact (hG.comp continuous_subtype_val.continuousOn fun z hz => hz).congr fun z hz => F2 z hz
  have hFcl : IsClosedMap F := fun Q hQ => by
    have e : F '' Q = Ψ '' {y | ∃ h : (y : X) ∈ A ∪ D, (⟨y, h⟩ : (A ∪ D : Set X)) ∈ Q} ∪ F '' (Q ∩ Subtype.val ⁻¹' D) := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        by_cases h : (z : X) ∈ A
        · exact Or.inl ⟨⟨z, h⟩, ⟨z.2, hz⟩, (F1 z h).symm⟩
        · exact Or.inr ⟨z, ⟨hz, z.2.resolve_left h⟩, rfl⟩
      · rintro (⟨y, ⟨h, hy⟩, rfl⟩ | ⟨z, hz, rfl⟩)
        · exact ⟨_, hy, F1 ⟨y, h⟩ y.2⟩
        · exact ⟨z, hz.1, rfl⟩
    rw [e]
    refine IsClosed.union (hΨ.isClosedMap _ ?_) ?_
    · have : {y : A | ∃ h : (y : X) ∈ A ∪ D, (⟨y, h⟩ : (A ∪ D : Set X)) ∈ Q} = (fun y : A => (⟨y, Or.inl y.2⟩ : (A ∪ D : Set X))) ⁻¹' Q := by
        ext y; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨_, h⟩⟩
      rw [this]; exact hQ.preimage (by fun_prop)
    · have e2 : F '' (Q ∩ Subtype.val ⁻¹' D) = D.restrict G '' ((fun y : D => (⟨y, Or.inr y.2⟩ : (A ∪ D : Set X))) ⁻¹' Q) := by
        ext w
        constructor
        · rintro ⟨z, ⟨hz, hzD⟩, rfl⟩; exact ⟨⟨z, hzD⟩, hz, (F2 z hzD).symm⟩
        · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, Or.inr y.2⟩, ⟨hy, y.2⟩, F2 _ y.2⟩
      rw [e2]; exact hG'.isClosedMap _ (hQ.preimage (by fun_prop))
  let Fh : (A ∪ D : Set X) ≃ₜ range F := (IsClosedEmbedding.of_continuous_injective_isClosedMap hFc hFi hFcl).isEmbedding.toHomeomorph
  let Λ : (range Ψ ∪ G '' D : Set Y) → X := fun w => (Fh.symm ⟨w, by rw [hFr]; exact w.2⟩ : (A ∪ D : Set X))
  have hΛ : ∀ z : (A ∪ D : Set X), ∀ h : F z ∈ range Ψ ∪ G '' D, Λ ⟨F z, h⟩ = z := fun z h => by
    show ((Fh.symm (Fh z) : (A ∪ D : Set X)) : X) = z
    rw [Fh.symm_apply_apply]
  refine ⟨Λ, ?_, ?_, fun y h => ?_, fun z hz h => ?_⟩
  · have : Λ = Subtype.val ∘ ((Homeomorph.setCongr hFr.symm).trans Fh.symm) := rfl
    rw [this]
    exact (hA.union hD).isClosedEmbedding_subtypeVal.comp (Homeomorph.isClosedEmbedding _)
  · ext z
    constructor
    · rintro ⟨w, rfl⟩; exact Subtype.coe_prop _
    · intro hz; exact ⟨⟨F ⟨z, hz⟩, hFr ▸ mem_range_self _⟩, hΛ ⟨z, hz⟩ _⟩
  · have e := F1 ⟨y, Or.inl y.2⟩ y.2
    have := hΛ ⟨y, Or.inl y.2⟩ (by rw [e]; exact h)
    simp only [e] at this; exact this
  · have e := F2 ⟨z, Or.inr hz⟩ hz
    have := hΛ ⟨z, Or.inr hz⟩ (by rw [e]; exact h)
    simp only [e] at this; exact this

universe u v

variable {S : Type v} [TopologicalSpace S] {θ : ℝ} [hθ0 : Fact (0 < θ)] {N M' : Type*} [TopologicalSpace N] [TopologicalSpace M'] {A₀ : SingularKStructure (-1) N} {ψ : OpenPartialHomeomorph N (ParticleSpace θ)}
  {A' : SingularKStructure (-1) M'} {φ : OpenPartialHomeomorph M' (Susp S)} {B : LiftedSingularHSStructure S} {x : Susp S} {t₀ δ : ℝ} {Φ : offFutures B x → ParticleSpace θ} {Ψ : offCones B x φ → N} {ρ₀ : S → ℝ≥0} {E : Susp S → ParticleSpace θ}

/-- The closed cones of `p`, up to the height `δ`. -/
def conesTo (θ t₀ δ : ℝ) : Set (ParticleSpace θ) := {w | rad w.2 ≤ |w.1 - t₀| ∧ |w.1 - t₀| ≤ δ}

/-- **What is not in the open cones of `p` in `C` above the height `δ`**, a closed subset of `N`. -/
def underCaps (ψ : OpenPartialHomeomorph N (ParticleSpace θ)) (t₀ δ : ℝ) : Set N := {z | z ∈ ψ.source → ψ z ∈ particleCones θ t₀ → |(ψ z).1 - t₀| ≤ δ}

omit hθ0 in
theorem mem_signed {w : ParticleSpace θ} (h : rad w.2 ≤ |w.1 - t₀|) : ∃ b, rad w.2 ≤ leafSign b * (w.1 - t₀) ∧ |w.1 - t₀| = leafSign b * (w.1 - t₀) := by
  rcases le_total 0 (w.1 - t₀) with k | k
  · exact ⟨true, by rw [abs_of_nonneg k] at h; simpa [leafSign] using h, by rw [abs_of_nonneg k]; simp [leafSign]⟩
  · exact ⟨false, by rw [abs_of_nonpos k] at h; simpa [leafSign] using h, by rw [abs_of_nonpos k]; simp [leafSign]⟩

omit hθ0 in
theorem IsConeChange.image_all (hE : IsConeChange B x t₀ Φ δ ρ₀ E) (hB : IsLiftedSingularHSSurface S B) (hx : x ∈ (Susp.O : Set (Susp S))) : E '' {z | z ∈ closedCones B ∧ z.r ≤ ρ₀ z.dir} = conesTo θ t₀ δ := by
  ext w
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    obtain ⟨b, hb⟩ := (closedCones_iff hB hx).1 h1
    have h3 : E z ∈ {w : ParticleSpace θ | rad w.2 ≤ leafSign b * (w.1 - t₀) ∧ leafSign b * (w.1 - t₀) ≤ δ} := hE.image b ▸ ⟨z, ⟨hb, h2⟩, rfl⟩
    have e : |(E z).1 - t₀| = leafSign b * ((E z).1 - t₀) := by rw [← ConeSlice.abs_leafSign_mul b, abs_of_nonneg ((rad_nonneg _).trans h3.1)]
    show rad _ ≤ |_| ∧ |_| ≤ δ
    rw [e]; exact h3
  · rintro ⟨h1, h2⟩
    obtain ⟨b, h3, h4⟩ := mem_signed h1
    obtain ⟨z, hz, rfl⟩ : w ∈ E '' coneBelow B ρ₀ b := by rw [hE.image]; exact ⟨h3, h4 ▸ h2⟩
    exact ⟨z, ⟨(closedCones_iff hB hx).2 ⟨b, hz.1⟩, hz.2⟩, rfl⟩

/-- **The surgery does not change the topology, under the caps.** In the relation `IsSurgery`, for a star-shaped `C₀` with its closed cones below the caps in the chart `φ`, there is a closed embedding `Λ` in `M'` of the closed set `underCaps` of `N`: it is `Ψ⁻¹` off the open cones, and `φ⁻¹ ∘ E⁻¹ ∘ ψ` on the closed cones below the caps. -/
theorem exists_change [T2Space N] [T2Space M'] (h : IsSurgery A₀ ψ A' φ B x t₀ Φ Ψ) (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) (hx : x ∈ (Susp.O : Set (Susp S))) (hE : IsConeChange B x t₀ Φ δ ρ₀ E)
    (hKφ : ∀ z : Susp S, z ∈ closedCones B → z.r ≤ ρ₀ z.dir → z ∈ φ.target) (hQψ : conesTo θ t₀ δ ⊆ ψ.target) :
    ∃ Λ : underCaps ψ t₀ δ → M', IsClosedEmbedding Λ ∧ (∀ y, y ∈ range Λ ↔ (y ∈ offCones B x φ ∨ (y ∈ φ.source ∧ (φ y).r ≤ ρ₀ (φ y).dir))) ∧
      (∀ (y : offCones B x φ) (k : Ψ y ∈ underCaps ψ t₀ δ), Λ ⟨Ψ y, k⟩ = y) ∧
      ∀ z, z ∈ closedCones B → z.r ≤ ρ₀ z.dir → ∀ k : ψ.symm (E z) ∈ underCaps ψ t₀ δ, Λ ⟨ψ.symm (E z), k⟩ = φ.symm z := by
  set K := {z : Susp S | z ∈ closedCones B ∧ z.r ≤ ρ₀ z.dir} with hK
  have hKφ' : K ⊆ φ.symm.source := fun z hz => hKφ z hz.1 hz.2
  have hEK : ∀ z ∈ K, E z ∈ ψ.target := fun z hz => hQψ (hE.image_all hB hx ▸ ⟨z, hz, rfl⟩)
  have hAc : IsClosed (offCones B x φ) := (φ.isOpen_inter_preimage (GX.AnnulusCollar.isClosed_offFutures hB hA hx).isOpen_compl).isClosed_compl
  have hΨc : IsClosedEmbedding Ψ := ⟨h.emb.embedding, by rw [h.range]; exact (ψ.isOpen_inter_preimage (isOpen_particleCones θ t₀)).isClosed_compl⟩
  have hD : IsCompact (φ.symm '' K) := hE.compact.image_of_continuousOn (φ.symm.continuousOn.mono hKφ')
  have hDm : ∀ {y}, y ∈ φ.symm '' K → y ∈ φ.source ∧ φ y ∈ K := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨φ.map_target (hKφ' hz), by rw [φ.right_inv (hKφ' hz)]; exact hz⟩
  let G : M' → N := fun y => ψ.symm (E (φ y))
  have hGc : ContinuousOn G (φ.symm '' K) :=
    ψ.symm.continuousOn.comp (hE.cont.comp (φ.continuousOn.mono fun y hy => (hDm hy).1) fun y hy => (hDm hy).2) fun y hy => hEK _ (hDm hy).2
  have hGi : InjOn G (φ.symm '' K) := fun y hy y' hy' e => by
    have h1 := ψ.symm.injOn (hEK _ (hDm hy).2) (hEK _ (hDm hy').2) e
    exact φ.injOn (hDm hy).1 (hDm hy').1 (hE.inj (hDm hy).2 (hDm hy').2 h1)
  haveI : CompactSpace (φ.symm '' K) := isCompact_iff_compactSpace.1 hD
  have hGe : IsClosedEmbedding ((φ.symm '' K).restrict G) := (continuousOn_iff_continuous_restrict.1 hGc).isClosedEmbedding (injOn_iff_injective.1 hGi)
  have hag : ∀ y : offCones B x φ, (y : M') ∈ φ.symm '' K → G y = Ψ y := fun y hy => by
    obtain ⟨h1, h2⟩ := hDm hy
    obtain ⟨h3, h4⟩ := h.reads y h1
    show ψ.symm (E (φ y)) = _
    rw [hE.ext ⟨φ y, h3⟩ h2.1 h2.2, ← h4, ψ.left_inv ((h.source_iff y).2 h1)]
  have hsep : ∀ y ∈ φ.symm '' K, G y ∈ range Ψ → y ∈ offCones B x φ := fun y hy hr hy' => by
    obtain ⟨h1, h2⟩ := hDm hy
    rw [h.range] at hr
    exact hr ⟨ψ.map_target (hEK _ h2), by rw [mem_preimage, ψ.right_inv (hEK _ h2), hE.off _ h2.1 h2.2]; exact hy'.2⟩
  obtain ⟨Λ, l1, l2, l3, l4⟩ := exists_pasting hAc hD.isClosed hΨc hGe hag hsep
  have hW : range Ψ ∪ G '' (φ.symm '' K) = underCaps ψ t₀ δ := by
    have e : G '' (φ.symm '' K) = ψ.symm '' conesTo θ t₀ δ := by
      rw [← hE.image_all hB hx, image_image, image_image]
      refine image_congr fun z hz => ?_
      show ψ.symm (E (φ (φ.symm z))) = _
      rw [φ.right_inv (hKφ' hz)]
    rw [e, h.range]
    ext z
    constructor
    · rintro (hz | ⟨w, hw, rfl⟩) h1 h2
      · exact absurd ⟨h1, h2⟩ hz
      · rw [ψ.right_inv (hQψ hw)]; exact hw.2
    · intro hz
      by_cases h1 : z ∈ ψ.source ∩ ψ ⁻¹' particleCones θ t₀
      · exact Or.inr ⟨ψ z, ⟨le_of_lt h1.2, hz h1.1 h1.2⟩, ψ.left_inv h1.1⟩
      · exact Or.inl h1
  let e := Homeomorph.setCongr hW.symm
  refine ⟨Λ ∘ e, l1.comp e.isClosedEmbedding, fun y => ?_, fun y k => l3 y (hW.symm ▸ k), fun z h1 h2 k => ?_⟩
  · rw [e.surjective.range_comp, l2]
    refine or_congr_right' fun hy => ⟨fun k => ⟨(hDm k).1, (hDm k).2.2⟩, fun k => ⟨φ y, ⟨?_, k.2⟩, φ.left_inv k.1⟩⟩
    have hy : y ∈ φ.source ∩ φ ⁻¹' (offFutures B x)ᶜ := by_contra hy
    exact compl_offFutures_subset hB hx hy.2
  · have h3 : φ (φ.symm z) = z := φ.right_inv (hKφ z h1 h2)
    have h4 := l4 (φ.symm z) ⟨z, ⟨h1, h2⟩, rfl⟩ (by show ψ.symm (E (φ (φ.symm z))) ∈ _; rw [h3, hW]; exact k)
    have h5 : G (φ.symm z) = ψ.symm (E z) := by show ψ.symm (E (φ (φ.symm z))) = _; rw [h3]
    simp only [h5] at h4; exact h4

/-- **The surgery does not change the topology**: in the relation `IsSurgery`, `C₀ = {r < ρ₀}` being star-shaped and `C` the tube `{|t − t₀| < δ, σ < R}`, `N` and `M'` are homeomorphic, by a homeomorphism that is `Ψ⁻¹` off the open cones, and is given on the closed cones by a change `E` of the cones. -/
theorem exists_total [T2Space N] [T2Space M'] {R : ℝ} (h : IsSurgery A₀ ψ A' φ B x t₀ Φ Ψ) (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) (hx : x ∈ (Susp.O : Set (Susp S))) (hE : IsConeChange B x t₀ Φ δ ρ₀ E) (hδR : δ < R)
    (hφ : φ.target = {z | z.r < ρ₀ z.dir}) (hψ : ψ.target = {w | |w.1 - t₀| < δ ∧ rad w.2 < R}) :
    ∃ Θ : N ≃ₜ M', (∀ y : offCones B x φ, Θ (Ψ y) = y) ∧ ∀ z, z ∈ closedCones B → z.r < ρ₀ z.dir → Θ (ψ.symm (E z)) = φ.symm z := by
  set K := {z : Susp S | z ∈ closedCones B ∧ z.r ≤ ρ₀ z.dir} with hK
  -- the heights
  have hht : ∀ z ∈ K, (rad (E z).2 ≤ |(E z).1 - t₀| ∧ |(E z).1 - t₀| ≤ δ) ∧ (|(E z).1 - t₀| = δ ↔ z.r = ρ₀ z.dir) := fun z hz => by
    obtain ⟨b, hb⟩ := (closedCones_iff hB hx).1 hz.1
    have h1 : E z ∈ {w : ParticleSpace θ | rad w.2 ≤ leafSign b * (w.1 - t₀) ∧ leafSign b * (w.1 - t₀) ≤ δ} := hE.image b ▸ ⟨z, ⟨hb, hz.2⟩, rfl⟩
    have e : |(E z).1 - t₀| = leafSign b * ((E z).1 - t₀) := by rw [← ConeSlice.abs_leafSign_mul b, abs_of_nonneg ((rad_nonneg _).trans h1.1)]
    rw [e]; exact ⟨h1, hE.top b z ⟨hb, hz.2⟩⟩
  have hEt : ∀ z ∈ closedCones B, z.r < ρ₀ z.dir → E z ∈ ψ.target := fun z hz hr => by
    obtain ⟨⟨a, c⟩, d⟩ := hht z ⟨hz, hr.le⟩
    have : |(E z).1 - t₀| < δ := lt_of_le_of_ne c fun k => hr.ne (d.1 k)
    rw [hψ]; exact ⟨this, by linarith⟩
  have hAc : IsClosed (offCones B x φ) := (φ.isOpen_inter_preimage (GX.AnnulusCollar.isClosed_offFutures hB hA hx).isOpen_compl).isClosed_compl
  have hΨc : IsClosedEmbedding Ψ := ⟨h.emb.embedding, by rw [h.range]; exact (ψ.isOpen_inter_preimage (isOpen_particleCones θ t₀)).isClosed_compl⟩
  set D := φ.source ∩ φ ⁻¹' closedCones B with hD
  have hDr : ∀ y ∈ D, (φ y).r < ρ₀ (φ y).dir := fun y hy => by have := φ.map_source hy.1; rwa [hφ] at this
  let G : M' → N := fun y => ψ.symm (E (φ y))
  have hGe : IsClosedEmbedding (D.restrict G) := by
    haveI : CompactSpace K := isCompact_iff_compactSpace.1 hE.compact
    have h1 : IsEmbedding (K.restrict E) := ((continuousOn_iff_continuous_restrict.1 hE.cont).isClosedEmbedding (injOn_iff_injective.1 hE.inj)).isEmbedding
    let j : D → K := fun y => ⟨φ y, y.2.2, (hDr y y.2).le⟩
    have h2 : IsEmbedding j := by
      have : IsEmbedding fun y : D => φ y := φ.isOpenEmbedding_restrict.isEmbedding.comp (IsEmbedding.inclusion (inter_subset_left : D ⊆ φ.source))
      exact IsEmbedding.of_comp (this.continuous.subtype_mk _) continuous_subtype_val this
    let l : D → ψ.symm.source := fun y => ⟨E (φ y), hEt _ y.2.2 (hDr y y.2)⟩
    have h3 : IsEmbedding l := by
      have : IsEmbedding fun y : D => E (φ y) := h1.comp h2
      exact IsEmbedding.of_comp (this.continuous.subtype_mk _) continuous_subtype_val this
    refine ⟨ψ.symm.isOpenEmbedding_restrict.isEmbedding.comp h3, ?_⟩
    have e : range (D.restrict G) = ψ.source ∩ ψ ⁻¹' closedParticleCones θ t₀ := by
      ext z
      constructor
      · rintro ⟨y, rfl⟩
        have k1 := hEt _ y.2.2 (hDr y y.2)
        refine ⟨ψ.map_target k1, ?_⟩
        show ψ (ψ.symm (E (φ y))) ∈ closedParticleCones θ t₀
        rw [ψ.right_inv k1]; exact (hht _ ⟨y.2.2, (hDr y y.2).le⟩).1.1
      · rintro ⟨k1, k2⟩
        have k3 : ψ z ∈ {w : ParticleSpace θ | |w.1 - t₀| < δ ∧ rad w.2 < R} := hψ ▸ ψ.map_source k1
        obtain ⟨w, hw, e⟩ : ψ z ∈ E '' {z | z ∈ closedCones B ∧ z.r ≤ ρ₀ z.dir} := by rw [hE.image_all hB hx]; exact ⟨k2, k3.1.le⟩
        have k4 : w.r < ρ₀ w.dir := lt_of_le_of_ne hw.2 fun k => by
          have := (hht w hw).2.2 k
          rw [e] at this; exact k3.1.ne this
        have k5 : w ∈ φ.target := by rw [hφ]; exact k4
        refine ⟨⟨φ.symm w, φ.map_target k5, by rw [mem_preimage, φ.right_inv k5]; exact hw.1⟩, ?_⟩
        show ψ.symm (E (φ (φ.symm w))) = z
        rw [φ.right_inv k5, e, ψ.left_inv k1]
    rw [e]; exact h.closed
  have hag : ∀ y : offCones B x φ, (y : M') ∈ D → G y = Ψ y := fun y hy => by
    obtain ⟨h3, h4⟩ := h.reads y hy.1
    show ψ.symm (E (φ y)) = _
    rw [hE.ext ⟨φ y, h3⟩ hy.2 (hDr y hy).le, ← h4, ψ.left_inv ((h.source_iff y).2 hy.1)]
  have hsep : ∀ y ∈ D, G y ∈ range Ψ → y ∈ offCones B x φ := fun y hy hr hy' => by
    have k1 := hEt _ hy.2 (hDr y hy)
    rw [h.range] at hr
    exact hr ⟨ψ.map_target k1, by rw [mem_preimage, ψ.right_inv k1, hE.off _ hy.2 (hDr y hy).le]; exact hy'.2⟩
  obtain ⟨Λ, l1, l2, l3, l4⟩ := exists_pasting hAc h.closed' hΨc hGe hag hsep
  have hW : range Ψ ∪ G '' D = univ := by
    refine eq_univ_of_forall fun z => ?_
    by_cases hz : z ∈ ψ.source ∩ ψ ⁻¹' particleCones θ t₀
    · right
      have k3 : ψ z ∈ {w : ParticleSpace θ | |w.1 - t₀| < δ ∧ rad w.2 < R} := hψ ▸ ψ.map_source hz.1
      obtain ⟨w, hw, e⟩ : ψ z ∈ E '' {z | z ∈ closedCones B ∧ z.r ≤ ρ₀ z.dir} := by rw [hE.image_all hB hx]; exact ⟨particleCones_subset θ t₀ hz.2, k3.1.le⟩
      have k4 : w.r < ρ₀ w.dir := lt_of_le_of_ne hw.2 fun k => by
        have := (hht w hw).2.2 k
        rw [e] at this; exact k3.1.ne this
      have k5 : w ∈ φ.target := by rw [hφ]; exact k4
      refine ⟨φ.symm w, ⟨φ.map_target k5, by rw [mem_preimage, φ.right_inv k5]; exact hw.1⟩, ?_⟩
      show ψ.symm (E (φ (φ.symm w))) = z
      rw [φ.right_inv k5, e, ψ.left_inv hz.1]
    · left; rw [h.range]; exact hz
  have hR : range Λ = univ := by
    rw [l2]
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ offCones B x φ
    · exact Or.inl hy
    · have hy := not_not.1 hy
      exact Or.inr ⟨hy.1, compl_offFutures_subset hB hx hy.2⟩
  let e := (Homeomorph.Set.univ N).symm.trans (Homeomorph.setCongr hW.symm)
  let Θ : N ≃ₜ M' := e.trans ((l1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hR)).trans (Homeomorph.Set.univ M'))
  have hΘ : ∀ z, Θ z = Λ ⟨z, hW.symm ▸ mem_univ z⟩ := fun _ => rfl
  refine ⟨Θ, fun y => l3 y _, fun z hz hr => ?_⟩
  have k5 : z ∈ φ.target := by rw [hφ]; exact hr
  have k6 : φ (φ.symm z) = z := φ.right_inv k5
  have k7 := l4 (φ.symm z) ⟨φ.map_target k5, by rw [mem_preimage, k6]; exact hz⟩ (hW.symm ▸ mem_univ _)
  have k8 : G (φ.symm z) = ψ.symm (E z) := by show ψ.symm (E (φ (φ.symm z))) = _; rw [k6]
  simp only [k8] at k7
  exact k7

end Change

/-! ## 4. A flat slab under its caps -/

/-! ### The flat slice is homotopic to the given one -/

section Homotopy

open GX.SingularChartStructure GX.SlicePush GX.SlicePushOff GX.SlicePushOffSeq GX.SmoothGraph GX.CauchySmoothing GX.CauchyTrap GX.CylindricalCaps GX.CylindricalBasis GX.CylindricalRetract GX.SmoothSlices GX.RadialGraph GX.GraphReplace GX.AcausalSlice GX.SurgeryKey GX.SphHemiCone

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {S P F O : Set M} {p : M} {θ : ℝ} [hθ0 : Fact (0 < θ)]

omit hθ0 in
/-- A homeomorphism with tracks from `S` moves `S` by a homotopy. -/
theorem homotopic_of_tracks {φ : M → ℝ} {H : M ≃ₜ M} (h : HasTracks C S P F φ H) : (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)).Homotopic ⟨fun z => H z, H.continuous.comp continuous_subtype_val⟩ := by
  obtain ⟨L, Φ, h1, h2, h3, -, -, h4, h5, -⟩ := h
  have hL : Continuous fun z : S => L z := continuousOn_iff_continuous_restrict.1 h1
  have hq : Continuous fun q : unitInterval × S => ((q.2 : M), (q.1 : ℝ) * L q.2) := (continuous_subtype_val.comp continuous_snd).prodMk ((continuous_subtype_val.comp continuous_fst).mul (hL.comp continuous_snd))
  refine ⟨⟨⟨fun q : unitInterval × S => Φ (q.2, q.1 * L q.2), ?_⟩, fun z => ?_, fun z => ?_⟩⟩
  · refine h3.comp_continuous hq fun q => ⟨q.2.2, mul_nonneg q.1.2.1 (h2 _ q.2.2), mul_le_of_le_one_left (h2 _ q.2.2) q.1.2.2⟩
  · show Φ (z, ((0 : unitInterval) : ℝ) * L z) = z
    rw [Icc.coe_zero, zero_mul]; exact h4 z z.2
  · show Φ (z, ((1 : unitInterval) : ℝ) * L z) = H z
    rw [Icc.coe_one, one_mul]; exact h5 z z.2

/-- **A homeomorphism supported in a ball of a chart into `𝒫_θ` about a point of the line is homotopic to the identity**: the straight homotopy, the ball being convex in the coordinates of `ℝ × ℂ`. -/
theorem homotopic_of_support [T2Space M] {e : OpenPartialHomeomorph M (ParticleSpace θ)} {t R : ℝ} {K : Set M} (h : M ≃ₜ M) (hK : IsCompact K) (hKs : K ⊆ e.source ∩ e ⁻¹' ball (t, apex) R) (hid : ∀ z ∉ K, h z = z) (htar : ball ((t, apex) : ParticleSpace θ) R ⊆ e.target) :
    (ContinuousMap.id M).Homotopic ⟨h, h.continuous⟩ := by
  classical
  -- the coordinates of `ℝ × ℂ`
  let c : ParticleSpace θ ≃ₜ ℝ × ℂ := (Homeomorph.refl ℝ).prodCongr polarHomeo
  have hc : ∀ w, c w = (w.1, polarHomeo w.2) := fun _ => rfl
  have hbc : ∀ w : ParticleSpace θ, w ∈ ball ((t, apex) : ParticleSpace θ) R ↔ |w.1 - t| < R ∧ Real.arctan ‖polarHomeo w.2‖ < R := fun w => by
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff, dist_comm, ← rad_eq_arctan]; rfl
  have hconv : ∀ w w' : ParticleSpace θ, w ∈ ball ((t, apex) : ParticleSpace θ) R → w' ∈ ball ((t, apex) : ParticleSpace θ) R → ∀ s ∈ Icc (0 : ℝ) 1, c.symm ((1 - s) • c w + s • c w') ∈ ball ((t, apex) : ParticleSpace θ) R := fun w w' hw hw' s hs => by
    rw [hbc] at hw hw' ⊢
    set v := c.symm ((1 - s) • c w + s • c w') with hv
    have h1 : c v = (1 - s) • c w + s • c w' := c.apply_symm_apply _
    have h2 : v.1 = (1 - s) * w.1 + s * w'.1 := congrArg Prod.fst h1
    have h3 : polarHomeo v.2 = (1 - s) • polarHomeo w.2 + s • polarHomeo w'.2 := congrArg Prod.snd h1
    have hs' : 0 ≤ 1 - s := by linarith [hs.2]
    constructor
    · rw [abs_lt] at hw hw' ⊢
      have := convex_Ioo (-R) R (show w.1 - t ∈ Ioo (-R) R from hw.1) (show w'.1 - t ∈ Ioo (-R) R from hw'.1) hs' hs.1 (by ring)
      rw [show v.1 - t = (1 - s) • (w.1 - t) + s • (w'.1 - t) by rw [h2]; simp only [smul_eq_mul]; ring]
      exact this
    · rw [h3]
      have h4 : ‖(1 - s) • polarHomeo w.2 + s • polarHomeo w'.2‖ ≤ max ‖polarHomeo w.2‖ ‖polarHomeo w'.2‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hs', Real.norm_of_nonneg hs.1]
        nlinarith [le_max_left ‖polarHomeo w.2‖ ‖polarHomeo w'.2‖, le_max_right ‖polarHomeo w.2‖ ‖polarHomeo w'.2‖, hs.1]
      refine (Real.arctan_strictMono.monotone h4).trans_lt ?_
      rcases max_choice ‖polarHomeo w.2‖ ‖polarHomeo w'.2‖ with k | k <;> rw [k]
      exacts [hw.2, hw'.2]
  have hhK : ∀ z ∈ K, h z ∈ K := fun z hz => by
    by_contra hn
    have := h.injective (hid _ hn)
    exact hn (this.symm ▸ hz)
  let W : Set M := e.source ∩ e ⁻¹' ball (t, apex) R
  have hW : IsOpen W := e.isOpen_inter_preimage isOpen_ball
  have hhW : ∀ z ∈ W, h z ∈ W := fun z hz => by
    by_cases k : z ∈ K
    · exact hKs (hhK z k)
    · rw [hid z k]; exact hz
  let G : unitInterval × M → M := fun q => if q.2 ∈ W then e.symm (c.symm ((1 - (q.1 : ℝ)) • c (e q.2) + (q.1 : ℝ) • c (e (h q.2)))) else q.2
  have hGW : ∀ q : unitInterval × M, q.2 ∈ W → G q = e.symm (c.symm ((1 - (q.1 : ℝ)) • c (e q.2) + (q.1 : ℝ) • c (e (h q.2)))) := fun q hq => if_pos hq
  have hGK : ∀ q : unitInterval × M, q.2 ∉ K → G q = q.2 := fun q hq => by
    by_cases k : q.2 ∈ W
    · rw [hGW q k, hid _ hq, ← add_smul, sub_add_cancel, one_smul, c.symm_apply_apply, e.left_inv k.1]
    · exact if_neg k
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun q => by
    by_cases k : q.2 ∈ K
    · have hop : IsOpen {q : unitInterval × M | q.2 ∈ W} := hW.preimage continuous_snd
      have hco : ContinuousOn (fun q : unitInterval × M => e.symm (c.symm ((1 - (q.1 : ℝ)) • c (e q.2) + (q.1 : ℝ) • c (e (h q.2))))) {q | q.2 ∈ W} := by
        refine e.continuousOn_symm.comp (c.symm.continuous.comp_continuousOn (ContinuousOn.add (ContinuousOn.smul (by fun_prop) ?_) (ContinuousOn.smul (by fun_prop) ?_))) fun q hq => htar (hconv _ _ hq.2 (hhW _ hq).2 _ q.1.2)
        · exact c.continuous.comp_continuousOn (e.continuousOn.comp continuous_snd.continuousOn fun q hq => hq.1)
        · exact c.continuous.comp_continuousOn (e.continuousOn.comp (h.continuous.comp continuous_snd).continuousOn fun q hq => (hhW _ hq).1)
      refine ((hco.congr fun q hq => hGW q hq).continuousAt (hop.mem_nhds (hKs k)))
    · have hop : IsOpen {q : unitInterval × M | q.2 ∉ K} := hK.isClosed.isOpen_compl.preimage continuous_snd
      exact continuous_snd.continuousAt.congr (eventually_of_mem (hop.mem_nhds k) fun q hq => (hGK q hq).symm)
  refine ⟨⟨⟨G, hGc⟩, fun z => ?_, fun z => ?_⟩⟩
  · show G (0, z) = z
    by_cases k : z ∈ W
    · rw [hGW (0, z) k]; simp [e.left_inv k.1]
    · exact if_neg k
  · show G (1, z) = h z
    by_cases k : z ∈ W
    · rw [hGW (1, z) k]; simp [e.left_inv (hhW z k).1]
    · rw [hGK (1, z) fun k' => k (hKs k'), hid z fun k' => k (hKs k')]

/-- `GX.AcausalSlice.exists_smooth_flat_of_isSided`, in a chart into `𝒫_θ` about a point of the line, with one thing more: `H` moves `S` by a homotopy. The proof is a copy, but for the last point. -/
theorem exists_smooth_flat_homotopic [T2Space M] [SecondCountableTopology M] [LocallyCompactSpace (SphHemiCone θ)] {e : OpenPartialHomeomorph M (ParticleSpace θ)} {ν : SphHemiCone θ → ℝ}
    {w₀ : EuclideanSpace ℝ (Fin 2)} (hap : (e p).2 = apex) (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality)
    (hs : IsSided C S P F) (hu : P ∪ S ∪ F = univ) (hcl : IsClosed S) (hpS : p ∈ S) (hpe : p ∈ e.source)
    (hchart : IsStaticChart A e (e p).2 ν w₀) {ρc : ℝ} (hρc : 0 < ρc) (hcap : IsCapCentre A e ν w₀ (e p).2 ρc)
    (hO : IsOpen O) (hSO : S ⊆ O) :
    ∃ (H : M ≃ₜ M) (ρ : ℝ), IsSmoothSpacelikeSurface A (H '' S) ∧ IsSided C (H '' S) (H '' P) (H '' F) ∧
      H '' P ∪ H '' S ∪ H '' F = univ ∧ (S ∪ F) ∩ (H '' S ∪ H '' P) ⊆ O ∧ (S ∪ P) ∩ (H '' S ∪ H '' F) ⊆ O ∧
      p ∈ H '' S ∧ (∀ z, H z ∈ A.sing ↔ z ∈ A.sing) ∧ IsGraphAt e (H '' S) p (fun _ => (e p).1) ρ ∧
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)).Homotopic ⟨fun z => H z, H.continuous.comp continuous_subtype_val⟩ := by
  have hiso := hchart.iso C hC
  obtain ⟨f, ρ₀, hg⟩ := exists_isGraphAt_of_isSided hs hiso hpe hpS
  have hfa : (e p).1 = f (e p).2 := fst_eq hg hpe hpS
  have hO' : e.target ∩ e.symm ⁻¹' O ∈ 𝓝 (e p) := by
    refine (e.isOpen_inter_preimage_symm hO).mem_nhds ⟨e.map_source hpe, ?_⟩
    rw [mem_preimage, e.left_inv hpe]; exact hSO hpS
  obtain ⟨σ, hσ, hσO⟩ := Metric.mem_nhds_iff.1 hO'
  obtain ⟨rc, hrc, hcpt⟩ := Metric.exists_isCompact_closedBall (e p).2
  obtain ⟨R, hR, h1, h2, h3, h4⟩ : ∃ R > 0, R < ρ₀ ∧ 3 * R < σ ∧ R ≤ rc ∧ R ≤ ρc := by
    have hm : 0 < min (min ρ₀ σ) (min rc ρc) := lt_min (lt_min hg.1 hσ) (lt_min hrc hρc)
    refine ⟨min (min ρ₀ σ) (min rc ρc) / 4, by linarith, ?_, ?_, ?_, ?_⟩
    · linarith [(min_le_left (min ρ₀ σ) (min rc ρc)).trans (min_le_left _ _)]
    · linarith [(min_le_left (min ρ₀ σ) (min rc ρc)).trans (min_le_right _ _)]
    · linarith [(min_le_right (min ρ₀ σ) (min rc ρc)).trans (min_le_left _ _)]
    · linarith [(min_le_right (min ρ₀ σ) (min rc ρc)).trans (min_le_right _ _)]
  have hKR : IsCompact (closedBall (e p).2 R) := hcpt.of_isClosed_subset isClosed_closedBall
    (closedBall_subset_closedBall h3)
  have ht3 : ball (e p) (3 * R) ⊆ e.target := fun q hq => (hσO (ball_subset_ball h2.le hq)).1
  have htar : ball (e p) R ⊆ e.target := (ball_subset_ball (by linarith)).trans ht3
  have hsubρ : closedBall (e p).2 R ⊆ ball (e p).2 ρ₀ := closedBall_subset_ball h1
  obtain ⟨τ, k, ε, hτ, hτR, hk, hε, hfε, hF⟩ := GX.SmoothSlices.exists_params hR h1 hKR hg.2.2.2
  rw [← hfa] at hfε hF
  have hcolumn : ∀ y ∈ closedBall (e p).2 R, ∀ t ∈ Icc (f y) (f y + ε), (t, y) ∈ ball (e p) (3 * R) :=
    fun y hy t ht => by
      have := abs_lt.1 (show |f y - (e p).1| < R - ε by linarith [hfε y hy])
      refine mem_ball_iff.2 ⟨?_, mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith))⟩
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
  have hfS : ∀ y ∈ closedBall (e p).2 R, e.symm (f y, y) ∈ S := fun y hy => by
    refine (hg.2.2.1 _ (mem_ball_iff.2 ⟨?_, hsubρ hy⟩)).2 rfl
    rw [mem_ball, Real.dist_eq]; linarith [hfε y hy]
  set L : Set M := e.symm '' ((fun y => (f y + ε, y)) '' closedBall (e p).2 R) with hL
  have hLc : IsCompact L := by
    have hfc : ContinuousOn f (closedBall (e p).2 R) := (lipschitz_of_strict hg.2.2.2).mono hsubρ
    refine (hKR.image_of_continuousOn ((hfc.add continuousOn_const).prodMk continuousOn_id)).image_of_continuousOn
      (e.continuousOn_symm.mono ?_)
    rintro _ ⟨y, hy, rfl⟩
    exact ht3 (hcolumn y hy (f y + ε) ⟨by linarith, le_rfl⟩)
  have hLF : L ⊆ F := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact hs.mem_future_of_lt (lt_vertical hiso y (by linarith) fun t ht => ht3 (hcolumn y hy t ht))
      (Or.inl (hfS y hy))
  -- the smoothing, above `S`, below what is out of `O`
  have hPc : Pᶜ = S ∪ F := (GX.CylindricalRetract.compl_eq hs hu).symm
  have hZF : Oᶜ ∩ Pᶜ ⊆ F := fun z hz => (hPc.subset hz.2).resolve_left fun h => hz.1 (hSO h)
  obtain ⟨K₁, γ, ℓ, φ, H₁, hH, hsp, hZH, hlt, hsing⟩ := exists_smoothing hA hC hs hu hcl ⟨p, hpS⟩
    ((hO.isClosed_compl.inter hs.isOpen_past.isClosed_compl).union hLc.isClosed) (union_subset hZF hLF)
  have hs₂ := hH.sided
  have hu₂ : H₁ '' P ∪ H₁ '' S ∪ H₁ '' F = univ := by rw [hH.image_union, hu]
  obtain ⟨F', hF1, hF2, hF3⟩ := exists_graph_of_isSided hs₂ hchart hC (c := e p) (r := R) ht3
    (fun q _ => hu₂ ▸ mem_univ _) (lo := f) (hi := fun y => f y + ε)
    (fun y hy => ⟨by
        have := abs_lt.1 (show |f y - (e p).1| < R - ε by linarith [hfε y (ball_subset_closedBall hy)])
        linarith [this.1], hs₂.mem_past_of_lt (hlt _ (hfS y (ball_subset_closedBall hy)))
          (Or.inl ⟨_, hfS y (ball_subset_closedBall hy), rfl⟩)⟩)
    (fun y hy => ⟨by
        have := abs_lt.1 (show |f y - (e p).1| < R - ε by linarith [hfε y (ball_subset_closedBall hy)])
        linarith [this.2], hZH (Or.inr ⟨_, ⟨y, ball_subset_closedBall hy, rfl⟩, rfl⟩)⟩)
    (fun y _ => by linarith)
  obtain ⟨hoff, hflat⟩ := hF F' fun y hy => ⟨(hF2 y hy).1.le, (hF2 y hy).2.le⟩
  have hNR : closedBall (e p).2 (R / 2) ⊆ ball (e p).2 R := closedBall_subset_ball (by linarith)
  obtain ⟨h, K, hKc, hKs, hKid, hhs, -, hsm, hsd, hun, hpm, hG⟩ := exists_flat_of_graph hC hchart hs₂ hsp
    hpe (R := R) (fun G g1 g2 g3 y hy hr => hcap G g1 g2 g3 y (hy.trans_le h4) hr) htar hF1 hF3
    (hKR.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall (by linarith))) hτ hτR hk
    (fun y hy => by
      have := abs_lt.1 (show |f y - (e p).1| < R - ε by
        linarith [hfε y (ball_subset_closedBall (hNR hy))])
      have := hF2 y (hNR hy)
      rw [abs_lt]; constructor <;> linarith [this.1, this.2]) hoff hflat
  have himg : ∀ T : Set M, H₁.trans h '' T = h '' (H₁ '' T) := fun T => by rw [image_image]; rfl
  have hKO : K ⊆ O := fun z hz => by
    have := (hσO (ball_subset_ball (by linarith : R ≤ σ) (hKs hz).2)).2
    rwa [mem_preimage, e.left_inv (hKs hz).1] at this
  refine ⟨H₁.trans h, τ / 2, ?_⟩
  rw [himg, himg, himg]
  refine ⟨hsm, hsd, by rw [hun, hu₂], ?_, ?_, hpm, fun z => (hhs _).trans (hsing z), hG, ?_⟩
  · rintro z ⟨hz, hz'⟩
    by_cases hzK : z ∈ K
    · exact hKO hzK
    rw [mem_union, mem_image_iff_of_notMem hKid hzK, mem_image_iff_of_notMem hKid hzK] at hz'
    by_contra hzO
    have := hZH (Or.inl ⟨hzO, hPc ▸ hz⟩)
    exact hz'.elim (fun h => disjoint_left.1 hs₂.disjoint_future h this) fun h =>
      disjoint_left.1 hs₂.disjoint h this
  · rintro z ⟨hz, hz'⟩
    by_cases hzK : z ∈ K
    · exact hKO hzK
    rw [mem_union, mem_image_iff_of_notMem hKid hzK, mem_image_iff_of_notMem hKid hzK] at hz'
    have hzF : z ∈ F := by
      rcases hz' with ⟨s, hs', rfl⟩ | h
      · exact hs.mem_future_of_lt (hlt s hs') (Or.inl hs')
      · exact hH.image_future_subset h
    exact (hz.elim (fun h => disjoint_left.1 hs.disjoint_future h hzF) fun h =>
      disjoint_left.1 hs.disjoint h hzF).elim
  · -- the tracks of the smoothing, then the straight homotopy of the flattening
    refine (homotopic_of_tracks hH.hasTracks).trans ?_
    have hk := homotopic_of_support (e := e) (t := (e p).1) (R := R) h hKc (fun z hz => ⟨(hKs hz).1, by
      have := (hKs hz).2
      rwa [show ((e p).1, (apex : SphHemiCone θ)) = e p from Prod.ext rfl hap.symm]⟩) hKid (by
        rw [show ((e p).1, (apex : SphHemiCone θ)) = e p from Prod.ext rfl hap.symm]; exact htar)
    exact hk.comp (ContinuousMap.Homotopic.refl (⟨fun z => H₁ z, H₁.continuous.comp continuous_subtype_val⟩ : C(S, M)))

variable {T : Type*} [TopologicalSpace T] {g : OpenPartialHomeomorph M (ParticleSpace θ)} {t₀ : ℝ} {N : Set M}

open GX.ParticleChart GX.SliceFlat in
/-- `GX.SmoothSlices.exists_cylinders_of_flat`, with the coordinates of a larger slab (`GX.SliceHomotopy.exists_larger_slab`). The proof is a copy, but for the last point. -/
theorem exists_cylinders_with_collar [T2Space M] [SigmaCompactSpace M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (hg : A.IsIso (particleStructure θ) g) {S : Set M}
    (hS : IsSmoothSpacelikeSurface A S) (hac : C.IsAcausal S) (hach : C.IsAchronal S)
    (hT : Nonempty (S ≃ₜ T)) (hpS : p ∈ S) (hpg : p ∈ g.source) (h0 : g p = (t₀, apex)) {ρ₁ : ℝ}
    (hG₁ : IsGraphAt g S p (fun _ => t₀) ρ₁) (hO : IsOpen O) (hSO : S ⊆ O) (hN : N ∈ 𝓝 p) :
    ∃ ρ r₀ : ℝ, IsGraphAt g S p (fun _ => t₀) ρ ∧ 0 < r₀ ∧ r₀ < Real.pi / 2 ∧
      ∀ δ r, 0 < δ → δ < r → r ≤ r₀ → particleTube g t₀ δ r ⊆ N ∧
        ∃ Sm Sp : Set M, IsSmoothSlab A C S O Sm Sp ∧ IsFlatCylinder A C T g p t₀ ρ δ r S Sm Sp ∧
          ∃ Θ : S × ℝ → M, IsOpenEmbedding Θ ∧ (∀ z, Θ (z, 0) = z) ∧ Θ '' (univ ×ˢ Ioo (-1) 1) = C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp ∧ IsClosed (Θ '' (univ ×ˢ Icc (-1) 1)) := by
  haveI := locallyCompactSpace_of_isParticleStructure hA
  have hps : p ∈ A.sing := (mem_sing_iff_of_isIso hg hpg).1 (by rw [h0])
  have hSs := (isSmoothSpacelikeSurface_iff.1 hS).1
  have hs := isSided_of_isAcausal hA hC hSs hac hach
  set O' : Set M := O ∩ (C.Iminus ⊤ S ∪ S ∪ C.Iplus ⊤ S) with hO'
  have hO'o : IsOpen O' := hO.inter hs.isOpen_union
  have hSO' : S ⊆ O' := fun z hz => ⟨hSO hz, Or.inl (Or.inr hz)⟩
  obtain ⟨-, β, K', G, V, δ₀, h', H, hpV, hSK⟩ :=
    exists_isPushBox_of_isIso hA hg hSs (hO'o.mem_nhds (hSO' hpS)) hpg hps hpS
  let b₀ : PushBox A O' := ⟨SphHemiCone θ, g, _, _, _, β, K', G, V, δ₀, h', H⟩
  obtain ⟨b, φ, f, ρ₂, ε₀, -, -, hε₀, hε₀ρ, hgf, hall⟩ := exists_isPushOffSeq_smooth hA hC hS hac hach hO'o hSO'
    inter_subset_right b₀ hpS hpV hSK
  -- the function of the push box is the constant `t₀` near the apex
  change IsGraphAt g S p f ρ₂ at hgf
  have hρ : 0 < min ρ₁ ρ₂ := lt_min hG₁.1 hgf.1
  have hft : ∀ y ∈ ball (g p).2 (min ρ₁ ρ₂), f y = t₀ := fun y hy => by
    have hq : (t₀, y) ∈ ball (g p) (min ρ₁ ρ₂) :=
      mem_ball_iff.2 ⟨by rw [h0]; exact mem_ball_self hρ, hy⟩
    exact ((hgf.2.2.1 _ (ball_subset_ball (min_le_right _ _) hq)).1
      ((hG₁.2.2.1 _ (ball_subset_ball (min_le_left _ _) hq)).2 rfl)).symm
  obtain ⟨r₁, hr₁, hsubN⟩ := exists_particleTube_subset hpg h0 hN
  have hπ := Real.pi_pos
  have hr₀ : 0 < min (min (min ρ₁ ρ₂ / 4) ε₀) (min r₁ (Real.pi / 4)) := by positivity
  have hG : IsGraphAt g S p (fun _ => t₀) (min ρ₁ ρ₂) :=
    ⟨hρ, (ball_subset_ball (min_le_left _ _)).trans hG₁.2.1,
      fun q hq => hG₁.2.2.1 q (ball_subset_ball (min_le_left _ _) hq),
      fun y _ y' _ hne => by simpa using dist_pos.2 hne⟩
  refine ⟨min ρ₁ ρ₂, min (min (min ρ₁ ρ₂ / 4) ε₀) (min r₁ (Real.pi / 4)), hG, hr₀,
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith), fun δ r hδ hδr hr => ?_⟩
  have e1 := hr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2 := hr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3 := hr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 := hr.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨s, s', J, J', -, -, -, hP, hsm, hgr⟩ := hall δ hδ (hδr.le.trans e2) (fun _ => 1) fun _ => one_pos
  have hSS : IsSlicePair A C T g p (fun _ => t₀) (min ρ₁ ρ₂) δ (J' '' S) (J '' S) :=
    isSlicePair_of_isPushOffSeq hA hC hT hP fun q hq => by
      have := hgr q (ball_subset_ball (min_le_right _ _) hq)
      rwa [hft q.2 (mem_ball_iff.1 hq).2] at this
  exact ⟨hsubN δ r hδr e3, J' '' S, J '' S,
    (isSmoothSlab_of_isPushOffSeq hA hC hSO' hP hsm).mono inter_subset_left,
    isFlatCylinder_of_isSlicePair hC hg hpg h0 hpS hs hG hSS hδ hδr (by linarith) (by linarith)
      hP.bot_subset_Iminus hP.subset_Iminus_top, GX.SliceHomotopy.exists_larger_slab hP hA hC⟩

end Homotopy

/-! ### The flat slab, and what is above the caps -/

section Flat

open GX.SingularChartStructure GX.SurgeryKey GX.SphHemiCone GX.SurgeryExample GX.ParticleChart GX.SliceFlat GX.SmoothGraph GX.SmoothSlices GX.SlicePush GX.SlicePushOff GX.CylindricalCaps GX.CylindricalRetract GX.AcausalSlice GX.CauchyTrap

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {T : Type*} [TopologicalSpace T] {θ : ℝ} [hθ0 : Fact (0 < θ)] {g : OpenPartialHomeomorph M (ParticleSpace θ)} {t₀ δ r ρ η : ℝ} {p : M} {S P F S' Sm Sp O Q : Set M}

/-- `GX.AcausalSlice.exists_flat_slab_of_isSided`, with the flat slice `S'` in the slab, and what its proof gives of the slices `S₋`, `S₊`. -/
theorem exists_flat_slab_core [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality) (hg : A.IsIso (particleStructure θ) g) (hs : IsSided C S P F) (hu : P ∪ S ∪ F = univ) (hcl : IsClosed S)
    (hT : Nonempty (S ≃ₜ T)) (hp : p ∈ S) (hpg : p ∈ g.source) (h0 : g p = (t₀, apex)) (hO : IsOpen O) (hSO : S ⊆ O) (hQ : Q ∈ 𝓝 p) :
    ∃ S' : Set M, IsSmoothSpacelikeSurface A S' ∧ C.IsAcausal S' ∧ p ∈ S' ∧ S' ⊆ O ∧ Nonempty (S' ≃ₜ T) ∧ (∃ k : S ≃ₜ S', (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)).Homotopic ⟨fun z => k z, continuous_subtype_val.comp k.continuous⟩) ∧ ∃ ρ r₀ : ℝ, IsGraphAt g S' p (fun _ => t₀) ρ ∧ 0 < r₀ ∧ r₀ < Real.pi / 2 ∧ ∀ δ r, 0 < δ → δ < r → r ≤ r₀ → particleTube g t₀ δ r ⊆ Q ∧ ∃ Sm Sp : Set M,
      IsSmoothSlab A C S' O Sm Sp ∧ IsFlatCylinder A C T g p t₀ ρ δ r S' Sm Sp ∧ IsSlabFor A C T p (particleTube g t₀ δ r) (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) Sm Sp ∧
      HasRegion C (S ∪ F) (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) O ∧ HasRegion C.dual (S ∪ P) (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) O ∧
      ∃ Θ : S' × ℝ → M, IsOpenEmbedding Θ ∧ (∀ z, Θ (z, 0) = z) ∧ Θ '' (univ ×ˢ Ioo (-1) 1) = C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp ∧ IsClosed (Θ '' (univ ×ˢ Icc (-1) 1)) := by
  haveI := locallyCompactSpace_of_isParticleStructure hA
  haveI := SphHemiCone.locallyCompactSpace (α := θ)
  obtain ⟨hchart, hcap⟩ := isCapCentre_of_isIso hg h0
  obtain ⟨H, ρ₁, h1, h2, h3, h4, h5, h6, -, h8, h9⟩ := exists_smooth_flat_homotopic (show (g p).2 = apex by rw [h0]) hA hC hs hu hcl hp hpg hchart one_pos hcap hO hSO
  have hS'O : H '' S ⊆ O := fun z hz => by
    rcases (hu ▸ mem_univ z : z ∈ P ∪ S ∪ F) with (h | h) | h
    exacts [h5 ⟨Or.inr h, Or.inl hz⟩, hSO h, h4 ⟨Or.inr h, Or.inl hz⟩]
  have hT' : Nonempty (H '' S ≃ₜ T) := hT.map (H.image S).symm.trans
  rw [h0] at h8
  obtain ⟨ρ, r₀, k1, k2, k3, k4⟩ := exists_cylinders_with_collar hA hC hg h1 h2.isAcausal h2.isAchronal hT' h6 hpg h0 h8 hO hS'O hQ
  refine ⟨H '' S, h1, h2.isAcausal, h6, hS'O, hT', ⟨H.image S, h9⟩, ρ, r₀, k1, k2, k3, fun δ r hδ hδr hr => ?_⟩
  obtain ⟨j1, Sm, Sp, j2, j3, j4⟩ := k4 δ r hδ hδr hr
  have hsz : IsTubeSize (fun _ => t₀) (g p).2 ρ r δ := by rw [h0]; exact isTubeSize_flat hδ hδr j3.room (hr.trans_lt k3)
  have hUQ := chartTube_subset_slab (T := T) (hchart.iso C hC) hpg h6 k1 j3.slices hsz
  rw [show (g p).2 = apex by rw [h0], particleTube_eq] at hUQ
  obtain ⟨r1, r2⟩ := hasRegion_of_slab hs hu h2 h3 h4 h5 j2
  exact ⟨j1, Sm, Sp, j2, j3, isSlabFor_of_slab j2 j3.slices hT' j3.isCylindrical j3.frontier_future j3.frontier_past hUQ, r1, r2, j4⟩

/-- A point of the ray from the apex to `w`, at the distance `m`. -/
theorem exists_on_ray (w : SphHemiCone θ) {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ rad w) : ∃ y : SphHemiCone θ, rad y = m ∧ dist y w = rad w - m := by
  rcases h0.eq_or_lt with rfl | h
  · exact ⟨apex, rad_eq_zero.2 rfl, by show dist apex w = _; rw [sub_zero]; rfl⟩
  have hw : 0 < rad w := h.trans_le h1
  obtain ⟨c, c0, c1, c2⟩ := Causal.GeodesicSpace.exists_geodesic (apex : SphHemiCone θ) w
  have hm : m / rad w ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hw).2 h1⟩
  have e : dist (apex : SphHemiCone θ) w = rad w := rfl
  refine ⟨c (m / rad w), ?_, ?_⟩
  · show dist apex (c (m / rad w)) = m
    rw [← c0, c2 0 ⟨le_rfl, zero_le_one⟩ _ hm, zero_sub, abs_neg, abs_of_nonneg hm.1, e, div_mul_cancel₀ _ hw.ne']
  · have h2 := c2 _ hm 1 ⟨zero_le_one, le_rfl⟩
    rw [c1, abs_sub_comm, abs_of_nonneg (by linarith [hm.2]), e, sub_mul, one_mul, div_mul_cancel₀ _ hw.ne'] at h2
    exact h2

/-- **Near `p` the slab has no point of the closed cones above the caps**: from the flat part of `S₊`, a little beyond the light cone, a time-like curve goes to any such point; and `S₊` is achronal. -/
theorem abs_le_of_mem_closure (hC : C.toPrecausality = A.precausality) (hg : A.IsIso (particleStructure θ) g) (h0 : g p = (t₀, apex)) (hη : ball ((t₀, apex) : ParticleSpace θ) (3 * η) ⊆ g.target) (hδ : 0 < δ) (hδr : δ < r)
    (h : IsSmoothSlab A C S' O Sm Sp) (h' : IsFlatCylinder A C T g p t₀ ρ δ r S' Sm Sp) {z : M} (hz : z ∈ closure (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp)) (hzg : z ∈ g.source) (hzb : g z ∈ ball ((t₀, apex) : ParticleSpace θ) η) (hzc : g z ∈ closedParticleCones θ t₀) :
    |(g z).1 - t₀| ≤ δ := by
  have hiso := (isStaticChart_of_isIso hg).iso C hC
  rw [mem_ball, Prod.dist_eq, Real.dist_eq, dist_apex] at hzb
  obtain ⟨b1, b2⟩ := max_lt_iff.1 hzb
  have b2 : rad (g z).2 < η := b2
  have b1 : |(g z).1 - t₀| < η := b1
  have hzc : rad (g z).2 ≤ |(g z).1 - t₀| := hzc
  have hroom := h'.room
  have hrel : ∀ a b : ParticleSpace θ, |a.1 - t₀| < η → rad a.2 < η → |b.1 - t₀| < η → dist a.2 b.2 < b.1 - a.1 → C.lt ⊤ (g.symm a) (g.symm b) := fun a b a1 a2 b1 hab => by
    refine (rel_of_ball hiso (N := ⊤) (δ := 2 * η) (fun q hq => hη ?_) (fun _ _ => trivial) ?_).2 hab
    · rw [mem_ball] at hq ⊢
      have : dist a ((t₀, apex) : ParticleSpace θ) < η := by rw [Prod.dist_eq, Real.dist_eq, dist_apex]; exact max_lt a1 a2
      linarith [dist_triangle q a ((t₀, apex) : ParticleSpace θ)]
    · linarith [(abs_lt.1 a1).1, (abs_lt.1 b1).2]
  by_contra hn
  have hn := not_le.1 hn
  -- the point of the flat part
  set m := min (rad (g z).2) ((δ + r) / 2) with hm
  obtain ⟨y, y1, y2⟩ := exists_on_ray (g z).2 (m := m) (le_min (rad_nonneg _) (by linarith)) (min_le_left _ _)
  have y3 : rad y < r := by rw [y1]; exact (min_le_right _ _).trans_lt (by linarith)
  have y4 : rad y < η := by rw [y1]; exact (min_le_left _ _).trans_lt b2
  have y5 : dist y (g z).2 < |(g z).1 - t₀| - δ := by
    rw [y2]
    rcases min_choice (rad (g z).2) ((δ + r) / 2) with e | e <;> rw [← hm] at e <;> rw [e] <;> linarith
  have hball : ∀ t, |t - t₀| = δ → ((t, y) : ParticleSpace θ) ∈ ball (g p) ρ := fun t ht => by
    rw [h0, mem_ball, Prod.dist_eq, Real.dist_eq, dist_apex, max_lt_iff, ht]
    exact ⟨by linarith, by show rad y < ρ; linarith⟩
  have ez : g.symm (g z) = z := g.left_inv hzg
  rcases le_total 0 ((g z).1 - t₀) with k | k
  · rw [abs_of_nonneg k] at hn y5 b1
    have e1 : |t₀ + δ - t₀| = δ := by rw [add_sub_cancel_left, abs_of_pos hδ]
    have h1 : g.symm (t₀ + δ, y) ∈ Sp := (h'.slices.graph_future _ (hball _ e1)).2 rfl
    have h2 := hrel (t₀ + δ, y) (g z) (by show |t₀ + δ - t₀| < η; rw [e1]; linarith) y4 (by rw [abs_of_nonneg k]; exact b1) (by show dist y (g z).2 < (g z).1 - (t₀ + δ); linarith)
    rw [ez] at h2
    obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 hz _ C.isOpen_Iplus ⟨_, h1, h2⟩
    exact disjoint_left.1 h.sided_future.disjoint w2.2 w1
  · rw [abs_of_nonpos k] at hn y5 b1
    have e1 : |t₀ - δ - t₀| = δ := by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
    have h1 : g.symm (t₀ - δ, y) ∈ Sm := (h'.slices.graph_past _ (hball _ e1)).2 rfl
    have h2 := hrel (g z) (t₀ - δ, y) (by rw [abs_of_nonpos k]; exact b1) b2 (by show |t₀ - δ - t₀| < η; rw [e1]; linarith) (by show dist (g z).2 y < (t₀ - δ) - (g z).1; rw [dist_comm]; linarith)
    rw [ez] at h2
    obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 hz _ C.isOpen_Iminus ⟨_, h1, h2⟩
    exact disjoint_left.1 h.sided_past.disjoint w1 w2.1

end Flat

section FlatSlab

open GX.SingularChartStructure GX.SurgeryKey GX.SphHemiCone GX.SurgeryExample GX.ParticleChart GX.SliceFlat GX.SmoothGraph GX.SmoothSlices GX.SlicePush GX.SlicePushOff GX.CylindricalCaps GX.CylindricalRetract GX.AcausalSlice GX.CauchyTrap

variable {N : Type*} [TopologicalSpace N] {A₀ : SingularKStructure (-1) N} {C : Causal.Causality N} {T : Type*} [TopologicalSpace T] {θ : ℝ} [hθ0 : Fact (0 < θ)] {ψ : OpenPartialHomeomorph N (ParticleSpace θ)} {t₀ : ℝ} {p : N} {S₁ O Q : Set N}

/-- **A slab `N₀` about a surface `S'` flat near `p`, under its caps.** `N` a spacetime with particles only, `S₁ ∋ p` a closed, edgeless, acausal slice with only `p` in the closed cones of `p` in the source of `ψ`, these being closed in `N`. As in `GX.SurgerySlice.exists_flat_isSlabFor`, and more is said:
* `S' ⊆ N₀`, `C^∞` off the lines, homeomorphic to `S₁`, through `p`, acausal for the curves in `N₀`, with only `p` in the closed cones of `p`;
* `S₋`, `S₊` are `{t = t₀ ∓ δ}` for `|t − t₀|, σ < r + δ`, so beyond the light cone too;
* the closure of `N₀` has no point of the closed cones of `p` with `|t − t₀| > δ`;
* `S₁` is moved on `S'` by a homotopy in `N`, and `N₀` is the band `S' × ]−1, 1[` in coordinates `S' × ℝ` of a larger open set of `N`. -/
theorem exists_flat_slab [T2Space N] [SecondCountableTopology N] (hN : A₀.IsParticleStructure) (hC : C.toPrecausality = A₀.precausality) (hψ : A₀.IsIso (particleStructure θ) ψ) (hcl : IsClosed S₁) (hS : A₀.IsEdgeless S₁) (hac : C.IsAcausal S₁) (hT : Nonempty (S₁ ≃ₜ T))
    (hp : p ∈ S₁) (hpψ : p ∈ ψ.source) (h0 : ψ p = (t₀, apex)) (hO : IsOpen O) (hSO : S₁ ⊆ O) (hQ : Q ∈ 𝓝 p) (hZ : IsClosed (ψ.source ∩ ψ ⁻¹' closedParticleCones θ t₀)) (hcone : ∀ z ∈ S₁, z ∈ ψ.source → ψ z ∈ closedParticleCones θ t₀ → z = p) :
    ∃ S' : Set N, IsSmoothSpacelikeSurface A₀ S' ∧ p ∈ S' ∧ S' ⊆ O ∧ Nonempty (S' ≃ₜ T) ∧ (∃ k : S₁ ≃ₜ S', (⟨Subtype.val, continuous_subtype_val⟩ : C(S₁, N)).Homotopic ⟨fun z => k z, continuous_subtype_val.comp k.continuous⟩) ∧ (∀ z ∈ S', z ∈ ψ.source → ψ z ∈ closedParticleCones θ t₀ → z = p) ∧
      ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < Real.pi / 2 ∧ ∀ δ r, 0 < δ → δ < r → r ≤ r₀ → particleTube ψ t₀ δ r ⊆ Q ∧ ∃ N₀ Sm Sp : Set N,
        IsSlabFor A₀ C T p (particleTube ψ t₀ δ r) N₀ Sm Sp ∧ IsSmoothSpacelikeSurface A₀ Sm ∧ IsSmoothSpacelikeSurface A₀ Sp ∧ closure N₀ ⊆ O ∧ S' ⊆ N₀ ∧
          (∀ V : Opens N, (V : Set N) ⊆ N₀ → ∀ a ∈ S', ∀ b ∈ S', C.le V a b → a = b) ∧
          (∀ w : ParticleSpace θ, |w.1 - t₀| < r + δ → rad w.2 < r + δ → w ∈ ψ.target ∧ (ψ.symm w ∈ Sm ↔ w.1 = t₀ - δ) ∧ (ψ.symm w ∈ Sp ↔ w.1 = t₀ + δ)) ∧
          (∀ z ∈ closure N₀, z ∈ ψ.source → ψ z ∈ closedParticleCones θ t₀ → |(ψ z).1 - t₀| ≤ δ) ∧
          ∃ Θ : S' × ℝ → N, IsOpenEmbedding Θ ∧ (∀ z, Θ (z, 0) = z) ∧ Θ '' (univ ×ˢ Ioo (-1) 1) = N₀ ∧ IsClosed (Θ '' (univ ×ˢ Icc (-1) 1)) := by
  haveI := locallyCompactSpace_of_isParticleStructure hN
  obtain ⟨W, hpW, O₁, hO₁, hSO₁, hOW, hOO, hA', hC', hs, hu, hT', key⟩ := exists_reduction hC hcl hS hac (fun x _ => hN x) hT hp hO hSO
  have hne : Nonempty W := ⟨⟨p, hpW⟩⟩
  set gW := (W.openPartialHomeomorphSubtypeCoe hne).trans ψ with hgW
  have hsrc : ∀ w : W, w ∈ gW.source ↔ (w : N) ∈ ψ.source := fun w => by
    rw [hgW, OpenPartialHomeomorph.trans_source, Opens.openPartialHomeomorphSubtypeCoe_source, univ_inter]; rfl
  have hval : ∀ w : W, gW w = ψ w := fun _ => rfl
  have hgiso : (A₀.restrictOpens W).IsIso (particleStructure θ) gW := (A₀.isIso_restrictOpens_incl W hne).trans hψ
  -- a ball of the chart in `W`
  obtain ⟨r₁, hr₁, hball⟩ := Metric.mem_nhds_iff.1 (h0 ▸ ψ.image_mem_nhds hpψ (inter_mem (W.isOpen.mem_nhds hpW) (ψ.open_source.mem_nhds hpψ)))
  have hη : 0 < r₁ / 3 := by linarith
  have hbt : ball ((t₀, apex) : ParticleSpace θ) (3 * (r₁ / 3)) ⊆ gW.target := fun w hw => by
    rw [mul_div_cancel₀ _ (three_ne_zero)] at hw
    obtain ⟨z, ⟨hz1, hz2⟩, rfl⟩ := hball hw
    exact gW.map_source (x := ⟨z, hz1⟩) ((hsrc _).2 hz2)
  have hsymm : ∀ w ∈ gW.target, (gW.symm w : N) = ψ.symm w ∧ w ∈ ψ.target := fun w hw => by
    have h1 := gW.map_target hw
    have h2 : ψ (gW.symm w : W) = w := gW.right_inv hw
    have h3 := (hsrc _).1 h1
    exact ⟨by rw [← ψ.left_inv h3, h2], by rw [← h2]; exact ψ.map_source h3⟩
  -- the open set, away from the closed cones beyond the ball
  let Z : Set W := {w | (w : N) ∈ ψ.source ∩ ψ ⁻¹' closedParticleCones θ t₀ ∧ ¬ ((w : N) ∈ ψ.source ∩ ψ ⁻¹' ball (t₀, apex) (r₁ / 3))}
  have hZc : IsClosed Z := (hZ.preimage continuous_subtype_val).inter ((ψ.isOpen_inter_preimage isOpen_ball).preimage continuous_subtype_val).isClosed_compl
  let OW : Set W := Subtype.val ⁻¹' O₁ ∩ Zᶜ
  have hOWo : IsOpen OW := (hO₁.preimage continuous_subtype_val).inter hZc.isOpen_compl
  have hSOW : (Subtype.val ⁻¹' S₁ : Set W) ⊆ OW := fun w hw => ⟨hSO₁ hw, fun h => h.2 ⟨h.1.1, by
    rw [hcone w hw h.1.1 h.1.2, mem_preimage, h0]; exact mem_ball_self hη⟩⟩
  have hpW' : (⟨p, hpW⟩ : W) ∈ gW.source := (hsrc _).2 hpψ
  obtain ⟨S', s1, s2, s3, s4, s5, ⟨k, hk⟩, ρ, r₀, s6, s7, s8, s9⟩ := exists_flat_slab_core (g := gW) (t₀ := t₀) hA' hC' hgiso hs hu (hcl.preimage continuous_subtype_val) hT' (p := ⟨p, hpW⟩) hp hpW' h0 hOWo hSOW
    (preimage_coe_mem_nhds_subtype.2 (mem_nhdsWithin_of_mem_nhds hQ))
  have hOW1 : OW ⊆ Subtype.val ⁻¹' O₁ := inter_subset_left
  have hSW : IsClosed ((Subtype.val : W → N) '' S') := isClosed_image_val hOW s1.1 (s4.trans hOW1)
  have hSh : Nonempty (((Subtype.val : W → N) '' S') ≃ₜ T) := s5.map (IsEmbedding.subtypeVal.homeomorphImage _).symm.trans
  -- the homotopy, in `N`
  let eS : (Subtype.val ⁻¹' S₁ : Set W) ≃ₜ S₁ :=
    { toFun := fun z => ⟨z.1, z.2⟩, invFun := fun z => ⟨⟨z.1, hOW (subset_closure (hSO₁ z.2))⟩, z.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  let eS' : S' ≃ₜ ((Subtype.val : W → N) '' S') := IsEmbedding.subtypeVal.homeomorphImage _
  have hSk : ∃ k : S₁ ≃ₜ ((Subtype.val : W → N) '' S'), (⟨Subtype.val, continuous_subtype_val⟩ : C(S₁, N)).Homotopic ⟨fun z => k z, continuous_subtype_val.comp k.continuous⟩ :=
    ⟨eS.symm.trans (k.trans eS'), (ContinuousMap.Homotopic.refl (⟨Subtype.val, continuous_subtype_val⟩ : C(W, N))).comp (hk.comp (ContinuousMap.Homotopic.refl (⟨eS.symm, eS.symm.continuous⟩ : C(S₁, (Subtype.val ⁻¹' S₁ : Set W)))))⟩
  -- a point of `OW` in the closed cones is in the ball
  have hOWb : ∀ w ∈ OW, (w : N) ∈ ψ.source → ψ w ∈ closedParticleCones θ t₀ → ψ w ∈ ball ((t₀, apex) : ParticleSpace θ) (r₁ / 3) := fun w hw h1 h2 => by
    by_contra h3; exact hw.2 ⟨⟨h1, h2⟩, fun h4 => h3 h4.2⟩
  have hSac : ∀ V : Opens N, V ≤ W → ∀ a ∈ (Subtype.val : W → N) '' S', ∀ b ∈ (Subtype.val : W → N) '' S', C.le V a b → a = b := by
    rintro V hV _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    exact congrArg Subtype.val (s2 a ha b hb (sub_le_iff.2 (C.le_mono hV h)))
  have hScone : ∀ z ∈ (Subtype.val : W → N) '' S', z ∈ ψ.source → ψ z ∈ closedParticleCones θ t₀ → z = p := by
    rintro _ ⟨w, hw, rfl⟩ h1 h2
    have hb := hOWb w (s4 hw) h1 h2
    have h2 : rad (ψ w).2 ≤ |(ψ w).1 - t₀| := h2
    have hiso := (isStaticChart_of_isIso hgiso).iso (sub C W) hC'
    have ew : gW.symm (ψ w) = w := gW.left_inv ((hsrc w).2 h1)
    have ep : gW.symm (t₀, apex) = ⟨p, hpW⟩ := by rw [← h0]; exact gW.left_inv hpW'
    have hb' := hb
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, dist_apex, max_lt_iff] at hb'
    have b1 : |(ψ w).1 - t₀| < r₁ / 3 := hb'.1
    have hsub : ∀ q ∈ ball ((t₀, apex) : ParticleSpace θ) (r₁ / 3), ball q (2 * (r₁ / 3)) ⊆ gW.target := fun q hq u hu => hbt (by
      rw [mem_ball] at hq hu ⊢; linarith [dist_triangle u q ((t₀, apex) : ParticleSpace θ)])
    rcases le_total 0 ((ψ w).1 - t₀) with k | k
    · rw [abs_of_nonneg k] at h2 b1
      have := (rel_of_ball hiso (N := ⊤) (δ := 2 * (r₁ / 3)) (p := (t₀, apex)) (q := ψ w) (hsub _ (mem_ball_self hη)) (fun _ _ => trivial) (by show (ψ w).1 - t₀ < _; linarith)).1 h2
      rw [ew, ep] at this
      exact congrArg Subtype.val (s2 _ s3 _ hw this).symm
    · rw [abs_of_nonpos k] at h2 b1
      have := (rel_of_ball hiso (N := ⊤) (δ := 2 * (r₁ / 3)) (p := ψ w) (q := (t₀, apex)) (hsub _ hb) (fun _ _ => trivial) (by show t₀ - (ψ w).1 < _; linarith)).1 (by
        show dist (ψ w).2 apex ≤ t₀ - (ψ w).1; rw [dist_apex]; linarith)
      rw [ew, ep] at this
      exact congrArg Subtype.val (s2 _ hw _ s3 this)
  refine ⟨Subtype.val '' S', isSmoothSpacelikeSurface_image_val s1 hSW hne, ⟨_, s3, rfl⟩, ?_, hSh, hSk, hScone, min r₀ (r₁ / 2), lt_min s7 (by linarith), (min_le_left _ _).trans_lt s8, fun δ r hδ hδr hr => ?_⟩
  · rintro _ ⟨w, hw, rfl⟩; exact hOO (subset_closure (s4 hw).1)
  obtain ⟨m1, Sm, Sp, m2, m3, m4, m5, m6, Θ, o1, o2, o3, o4⟩ := s9 δ r hδ hδr (hr.trans (min_le_left _ _))
  have hr' := hr.trans (min_le_right _ _)
  have hmono : ∀ {D : Causal.Causality W} {E' : Set W}, HasRegion D E' ((sub C W).Iplus ⊤ Sm ∩ (sub C W).Iminus ⊤ Sp) OW → HasRegion D E' ((sub C W).Iplus ⊤ Sm ∩ (sub C W).Iminus ⊤ Sp) (Subtype.val ⁻¹' O₁) := by
    rintro D E' ⟨B, b1, b2, b3⟩; exact ⟨B, b1, b2.trans hOW1, b3⟩
  obtain ⟨n1, n2, n3, n4, -⟩ := key m4 m2.smooth_past m2.smooth_future (m2.closure_subset.trans hOW1) (hmono m5) (hmono m6)
  have ht : (Subtype.val : W → N) '' particleTube gW t₀ δ r = particleTube ψ t₀ δ r := by
    ext z
    constructor
    · rintro ⟨w, ⟨h1, h2⟩, rfl⟩; exact ⟨(hsrc w).1 h1, h2⟩
    · rintro hz
      obtain ⟨w, hw, e⟩ := hball (show ψ z ∈ Metric.ball (t₀, apex) r₁ by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, dist_apex]
        exact max_lt (hz.2.1.trans (by linarith)) (hz.2.2.trans (by linarith)))
      have hzW : z ∈ W := ψ.injOn hw.2 hz.1 e ▸ hw.1
      exact ⟨⟨z, hzW⟩, ⟨(hsrc _).2 hz.1, hz.2⟩, rfl⟩
  rw [ht] at n1
  refine ⟨ht ▸ image_subset_iff.2 m1, _, _, _, n1, n2, n3, n4, image_mono m2.mid_subset, fun V hV => hSac V fun z hz => ?_, fun w w1 w2 => ?_, fun z hz h1 h2 => ?_, ?_⟩
  · obtain ⟨w, -, rfl⟩ := hV hz; exact w.2
  · have hwb : w ∈ ball (gW ⟨p, hpW⟩) ρ := by
      rw [hval, h0, mem_ball, Prod.dist_eq, Real.dist_eq, dist_apex]
      have := m3.room
      exact max_lt (w1.trans (by linarith)) (w2.trans (by linarith))
    have hwt : w ∈ gW.target := s6.2.1 hwb
    obtain ⟨e1, e2⟩ := hsymm w hwt
    have hm : ∀ {U : Set W}, ψ.symm w ∈ (Subtype.val : W → N) '' U ↔ gW.symm w ∈ U := fun {U} => by
      rw [← e1]; exact ⟨fun ⟨u, hu, e⟩ => Subtype.ext e ▸ hu, fun h => ⟨_, h, rfl⟩⟩
    exact ⟨e2, hm.trans (m3.slices.graph_past w hwb), hm.trans (m3.slices.graph_future w hwb)⟩
  · have hzO : z ∈ closure O₁ := closure_mono (image_subset_iff.2 (subset_closure.trans (m2.closure_subset.trans hOW1))) hz
    have hz' : (⟨z, hOW hzO⟩ : W) ∈ closure ((sub C W).Iplus ⊤ Sm ∩ (sub C W).Iminus ⊤ Sp) := closure_subtype.2 hz
    exact abs_le_of_mem_closure (g := gW) (p := ⟨p, hpW⟩) hC' hgiso h0 hbt hδ hδr m2 m3 hz' ((hsrc _).2 h1) (hOWb _ (m2.closure_subset hz') h1 h2) h2
  · -- the coordinates
    refine ⟨fun q => (Θ (eS'.symm q.1, q.2) : N), W.isOpen.isOpenEmbedding_subtypeVal.comp (o1.comp (eS'.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding), fun z => ?_, ?_, ?_⟩
    · show ((Θ (eS'.symm z, 0) : W) : N) = z
      rw [o2]; exact congrArg Subtype.val (eS'.apply_symm_apply z)
    · rw [← o3]
      ext z
      constructor
      · rintro ⟨q, ⟨-, hq⟩, rfl⟩; exact ⟨_, ⟨(eS'.symm q.1, q.2), ⟨trivial, hq⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨q, ⟨-, hq⟩, rfl⟩, rfl⟩; exact ⟨(eS' q.1, q.2), ⟨trivial, hq⟩, by simp⟩
    · have e : (fun q : ((Subtype.val : W → N) '' S') × ℝ => (Θ (eS'.symm q.1, q.2) : N)) '' (univ ×ˢ Icc (-1) 1) = (Subtype.val : W → N) '' (Θ '' (univ ×ˢ Icc (-1) 1)) := by
        ext z
        constructor
        · rintro ⟨q, ⟨-, hq⟩, rfl⟩; exact ⟨_, ⟨(eS'.symm q.1, q.2), ⟨trivial, hq⟩, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨q, ⟨-, hq⟩, rfl⟩, rfl⟩; exact ⟨(eS' q.1, q.2), ⟨trivial, hq⟩, by simp⟩
      rw [e]
      refine isClosed_image_val hOW o4 ?_
      rw [← GX.SliceHomotopy.closure_band o1.continuous o4, o3]
      exact m2.closure_subset.trans hOW1

end FlatSlab

/-! ## 5. The surgery restricted to smaller open sets -/

section Restrict

open GX.SingularChartStructure GX.SurgeryKey GX.AnnulusIso GX.SphHemiCone GX.EndsProjective GX.SurgeryExample GX.ParticleChart GX.SurgerySlice

universe u v

variable {M : Type u} [TopologicalSpace M] {S : Type v} [TopologicalSpace S] {𝓐 : SingularKStructure (-1) M} {p₀ : M} {B : LiftedSingularHSStructure S} {φ : OpenPartialHomeomorph M (Susp S)} {θ : ℝ} [hθ0 : Fact (0 < θ)]
  {N : Type*} [TopologicalSpace N] {A₀ : SingularKStructure (-1) N} {ψ : OpenPartialHomeomorph N (ParticleSpace θ)} {x : Susp S} {t₀ : ℝ} {Φ : offFutures B x → ParticleSpace θ} {C₁ M₁ C₂ M₂ : Opens M} {D N₂ : Opens N} {p : N}

/-- `ψ` read on the open set `N₂`, with source `D`. -/
def subChart (ψ : OpenPartialHomeomorph N (ParticleSpace θ)) (D N₂ : Opens N) (p : N₂) : OpenPartialHomeomorph N₂ (ParticleSpace θ) :=
  (N₂.openPartialHomeomorphSubtypeCoe ⟨p⟩).trans (ψ.restrOpen D D.isOpen)

omit hθ0 in
theorem subChart_apply (p z : N₂) : subChart ψ D N₂ p z = ψ z := rfl

omit hθ0 in
theorem mem_subChart_source {p z : N₂} (h : (D : Set N) ⊆ ψ.source) : z ∈ (subChart ψ D N₂ p).source ↔ (z : N) ∈ D := by
  rw [subChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.restrOpen_source, Opens.openPartialHomeomorphSubtypeCoe_source, univ_inter, mem_preimage, Opens.openPartialHomeomorphSubtypeCoe_coe]
  exact ⟨fun h1 => h1.2, fun h1 => ⟨h h1, h1⟩⟩

omit hθ0 in
theorem subChart_target {p : N₂} (h : (D : Set N) ⊆ ψ.source) (h1 : D ≤ N₂) : (subChart ψ D N₂ p).target = ψ '' D := by
  ext w
  constructor
  · intro hw
    exact ⟨_, (mem_subChart_source h).1 ((subChart ψ D N₂ p).map_target hw), (subChart ψ D N₂ p).right_inv hw⟩
  · rintro ⟨z, hz, rfl⟩
    exact (subChart ψ D N₂ p).map_source (x := ⟨z, h1 hz⟩) ((mem_subChart_source h).2 hz)

/-- **The surgery on smaller open sets.** `M₁` is obtained from `N` by the surgery that replaces `C` by `C₁`; `M₂ ⊆ M₁` and `N₂ ⊆ N` are open sets that correspond by `Ψ` off the open cones, and so do `C₂ ⊆ C₁` and `D ⊆ C`; `M₂` has no point of the closed cones of `p₀` in `C₁` but those of `C₂`, `N₂` no point of the closed cones of `p` in `C` but those of `D`.
Then `M₂` is obtained from `N₂` by the surgery that replaces `D` by `C₂`, with the restriction of `Ψ`. -/
theorem exists_restrict {hp₁ : p₀ ∈ M₁} {Ψ : offCones B x (localChart φ C₁ M₁ ⟨p₀, hp₁⟩) → N} (h : IsSurgery A₀ ψ (𝓐.restrictOpens M₁) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩) B x t₀ Φ Ψ) (hB : IsLiftedSingularHSSurface S B) (hx : x ∈ (Susp.O : Set (Susp S))) (hφ : 𝓐.IsIso (B.kSuspStructure (-1)) φ) (hφx : φ p₀ = x)
    (hC₁ : (C₁ : Set M) ⊆ φ.source) (hC : C₂ ≤ C₁) (hCM : C₂ ≤ M₂) (hM : M₂ ≤ M₁) (hp₀ : p₀ ∈ C₂) (hD : (D : Set N) ⊆ ψ.source) (hDN : D ≤ N₂) (hpD : p ∈ D) (hψp : ψ p = (t₀, apex))
    (hΨD : ∀ y, Ψ y ∈ D ↔ ((y : M₁) : M) ∈ C₂) (hΨN : ∀ y, Ψ y ∈ N₂ ↔ ((y : M₁) : M) ∈ M₂) (hcM : ∀ y ∈ M₂, y ∈ C₁ → φ y ∈ closedCones B → y ∈ C₂) (hcN : ∀ z ∈ N₂, z ∈ ψ.source → ψ z ∈ closedParticleCones θ t₀ → z ∈ D) :
    ∃ Ψ₂ : offCones B x (localChart φ C₂ M₂ ⟨p₀, hCM hp₀⟩) → N₂, IsSurgery (A₀.restrictOpens N₂) (subChart ψ D N₂ ⟨p, hDN hpD⟩) (𝓐.restrictOpens M₂) (localChart φ C₂ M₂ ⟨p₀, hCM hp₀⟩) B x t₀ Φ Ψ₂ ∧
      ∀ (y : offCones B x (localChart φ C₂ M₂ ⟨p₀, hCM hp₀⟩)) (y' : offCones B x (localChart φ C₁ M₁ ⟨p₀, hp₁⟩)), ((y : M₂) : M) = ((y' : M₁) : M) → (Ψ₂ y : N) = Ψ y' := by
  have hC₂ : (C₂ : Set M) ⊆ φ.source := (show (C₂ : Set M) ⊆ C₁ from hC).trans hC₁
  have hs₁ := fun y => mem_localChart_source (φ := φ) (C₀ := C₁) (M' := M₁) (p := ⟨p₀, hp₁⟩) (y := y) hC₁
  have hs₂ := fun y => mem_localChart_source (φ := φ) (C₀ := C₂) (M' := M₂) (p := ⟨p₀, hCM hp₀⟩) (y := y) hC₂
  have hsD := fun z => mem_subChart_source (ψ := ψ) (D := D) (N₂ := N₂) (p := ⟨p, hDN hpD⟩) (z := z) hD
  -- the two sets off the open cones
  have hoff : ∀ y : M₂, y ∈ offCones B x (localChart φ C₂ M₂ ⟨p₀, hCM hp₀⟩) ↔ (⟨y, hM y.2⟩ : M₁) ∈ offCones B x (localChart φ C₁ M₁ ⟨p₀, hp₁⟩) := fun y => by
    refine not_congr ⟨fun ⟨k1, k2⟩ => ⟨(hs₁ _).2 (hC ((hs₂ _).1 k1)), k2⟩, fun ⟨k1, k2⟩ => ⟨(hs₂ _).2 (hcM y y.2 ((hs₁ _).1 k1) (compl_offFutures_subset hB hx k2)), k2⟩⟩
  let j : offCones B x (localChart φ C₂ M₂ ⟨p₀, hCM hp₀⟩) → offCones B x (localChart φ C₁ M₁ ⟨p₀, hp₁⟩) := fun y => ⟨⟨(y : M₂), hM (y : M₂).2⟩, (hoff y).1 y.2⟩
  have hjv : ∀ y, ((j y : M₁) : M) = ((y : M₂) : M) := fun _ => rfl
  have hj : IsEmbedding j := by
    have h1 : Continuous j := Continuous.subtype_mk (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _) _
    have h2 : Continuous fun y : offCones B x (localChart φ C₁ M₁ ⟨p₀, hp₁⟩) => ((y : M₁) : M) := continuous_subtype_val.comp continuous_subtype_val
    have h3 : IsEmbedding fun y : offCones B x (localChart φ C₂ M₂ ⟨p₀, hCM hp₀⟩) => ((y : M₂) : M) := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    exact IsEmbedding.of_comp h1 h2 h3
  let Ψ₂ : offCones B x (localChart φ C₂ M₂ ⟨p₀, hCM hp₀⟩) → N₂ := fun y => ⟨Ψ (j y), (hΨN _).2 (y : M₂).2⟩
  have hv : ∀ y, (Ψ₂ y : N) = Ψ (j y) := fun _ => rfl
  refine ⟨Ψ₂, ⟨h.key, ?_, ?_, isIso_localChart hφ _, ?_, ?_, ?_, ⟨?_, fun y => ?_, ?_⟩, ?_, fun y => ?_, fun y hy => ?_⟩, fun y y' e => ?_⟩
  · exact (A₀.isIso_restrictOpens_incl N₂ ⟨⟨p, hDN hpD⟩⟩).trans (isIso_restrOpen h.iso D)
  · rw [subChart_target hD hDN]; exact ⟨p, hpD, hψp⟩
  · rw [mem_localChart_target hC₂ hCM]; exact ⟨p₀, hp₀, hφx⟩
  · convert h.closed.preimage (continuous_subtype_val (p := fun z => z ∈ N₂)) using 1
    ext z
    exact ⟨fun k => ⟨hD ((hsD _).1 k.1), k.2⟩, fun k => ⟨(hsD _).2 (hcN z z.2 k.1 k.2), k.2⟩⟩
  · convert h.closed'.preimage (show Continuous fun y : M₂ => (⟨y, hM y.2⟩ : M₁) by fun_prop) using 1
    ext y
    exact ⟨fun k => ⟨(hs₁ _).2 (hC ((hs₂ _).1 k.1)), k.2⟩, fun k => ⟨(hs₂ _).2 (hcM y y.2 ((hs₁ _).1 k.1) k.2), k.2⟩⟩
  · exact IsEmbedding.of_comp (Continuous.subtype_mk (h.emb.embedding.continuous.comp hj.continuous) _) continuous_subtype_val (h.emb.embedding.comp hj)
  · exact h.emb.sing (j y)
  · rintro y _ ⟨f, hf, hne, rfl⟩ hy _ ⟨f', hf', hne', rfl⟩ hy'
    have hy1 : ((y : M₂) : M) ∈ f.source := by rwa [OpenPartialHomeomorph.subtypeRestr_source] at hy
    have hy2 : (Ψ₂ y : N) ∈ f'.source := by rwa [OpenPartialHomeomorph.subtypeRestr_source] at hy'
    obtain ⟨g, hg⟩ := h.emb.reads (j y) _ ⟨f, hf, ⟨⟨p₀, hp₁⟩⟩, rfl⟩ (by rw [OpenPartialHomeomorph.subtypeRestr_source]; exact hy1) f' hf' hy2
    exact ⟨g, hj.continuous.continuousAt.eventually hg⟩
  · ext z
    constructor
    · rintro ⟨y, rfl⟩ ⟨k1, k2⟩
      have : Ψ (j y) ∈ range Ψ := mem_range_self _
      rw [h.range] at this
      exact this ⟨hD ((hsD _).1 k1), k2⟩
    · intro k
      obtain ⟨y, hy⟩ : (z : N) ∈ range Ψ := by
        rw [h.range]; rintro ⟨k1, k2⟩
        exact k ⟨(hsD _).2 (hcN z z.2 k1 (particleCones_subset θ t₀ k2)), k2⟩
      have hyM : ((y : M₁) : M) ∈ M₂ := (hΨN y).1 (hy ▸ z.2)
      refine ⟨⟨⟨(y : M₁), hyM⟩, (hoff _).2 y.2⟩, Subtype.ext ?_⟩
      rw [hv]; exact hy
  · rw [hsD, hs₂, hv, hΨD]
  · obtain ⟨k1, k2⟩ := h.reads (j y) ((hs₁ _).2 (hC ((hs₂ _).1 hy)))
    exact ⟨k1, k2⟩
  · rw [hv]; exact congrArg Ψ (Subtype.ext (Subtype.ext e))

end Restrict

/-! ## 6. The clauses of a smooth space-like surface move by an isometry -/

section Transport

open GX.SingularChartStructure GX.SmoothGraph GX.SlicePush

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {A : SingularKStructure (-1) M} {A' : SingularKStructure (-1) N} {χ : OpenPartialHomeomorph M N} {X : Set M} {z : M}

/-- **The clauses of a smooth space-like surface at a point move by an isometry between open sets.** -/
theorem smoothClausesAt_image (hχ : A.IsIso A' χ) (hz : z ∈ χ.source) (hzX : z ∈ X) (h : SmoothClausesAt A X z) : SmoothClausesAt A' (χ '' (X ∩ χ.source)) (χ z) := by
  replace h : SmoothClausesAt A (X ∩ χ.source) z := smoothClausesAt_congr χ.open_source hz (fun w hw => and_iff_left hw) h
  set T := X ∩ χ.source
  have hTU : T ⊆ χ.source := inter_subset_right
  have hzT : z ∈ T := ⟨hzX, hz⟩
  have hreg : ∀ w ∈ χ.source, χ w ∉ A'.sing ↔ w ∉ A.sing := fun w hw => not_congr (hχ.1 w hw)
  -- the regular part, for one of the two classes of surfaces
  have key : ∀ {cl : Set M → Prop} {cl' : Set N → Prop}, (∀ T' : Set M, T' ⊆ χ.source → T' ⊆ A.singᶜ → cl T' → cl' (χ '' T')) → (∀ (T' : Set M) (O : Set M), IsOpen O → cl T' → cl (T' ∩ O)) →
      (∃ Q : Set M, IsOpen Q ∧ z ∈ Q ∧ ∃ T' : Set M, cl T' ∧ (T ∩ A.singᶜ) ∩ Q ⊆ T' ∧ T' ∩ Q ⊆ T ∩ A.singᶜ) →
      ∃ Q : Set N, IsOpen Q ∧ χ z ∈ Q ∧ ∃ T' : Set N, cl' T' ∧ (χ '' T ∩ A'.singᶜ) ∩ Q ⊆ T' ∧ T' ∩ Q ⊆ χ '' T ∩ A'.singᶜ := by
    rintro cl cl' h1 h2 ⟨Q, hQ, hzQ, T', hT', h3, h4⟩
    refine ⟨χ '' (Q ∩ χ.source), χ.isOpen_image_of_subset_source (hQ.inter χ.open_source) inter_subset_right, ⟨z, ⟨hzQ, hz⟩, rfl⟩, χ '' (T' ∩ (Q ∩ χ.source)), h1 _ (fun w hw => hw.2.2) (fun w hw => (h4 ⟨hw.1, hw.2.1⟩).2) (h2 _ _ (hQ.inter χ.open_source) hT'), ?_, ?_⟩
    · rintro _ ⟨⟨⟨w, hw, rfl⟩, hw'⟩, ⟨v, hv, e⟩⟩
      obtain rfl := χ.injOn hv.2 (hTU hw) e
      exact ⟨v, ⟨h3 ⟨⟨hw, (hreg v hv.2).1 hw'⟩, hv.1⟩, hv⟩, rfl⟩
    · rintro _ ⟨⟨w, ⟨hw, hw'⟩, rfl⟩, -⟩
      have := h4 ⟨hw, hw'.1⟩
      exact ⟨⟨w, this.1, rfl⟩, (hreg w hw'.2).2 this.2⟩
  obtain ⟨⟨⟨⟨U, hU, hac⟩, U', hU', hE⟩, hC1⟩, hsm⟩ := h
  refine ⟨⟨⟨⟨χ '' (U ∩ χ.source), χ.image_mem_nhds hz (inter_mem hU (χ.open_source.mem_nhds hz)), ?_⟩, χ '' (U' ∩ χ.source), χ.image_mem_nhds hz (inter_mem hU' (χ.open_source.mem_nhds hz)), ?_⟩, fun hs => ?_⟩, fun hs => ?_⟩
  · have hsub : χ '' (U ∩ χ.source) ∩ χ '' T ⊆ χ '' ((U ∩ χ.source) ∩ T) := by
      rintro _ ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
      obtain rfl : b = a := χ.injOn (hTU hb) ha.2 hab
      exact ⟨b, ⟨ha, hb⟩, rfl⟩
    refine IsAchronalFor.mono_set ?_ hsub
    exact hχ.isAchronalFor_image (isKInvariant_kle _) inter_subset_right (fun _ h => h.1.2) ((hac.mono_open inter_subset_left).mono_set fun _ h => ⟨h.1.1, h.2⟩)
  · have hUs : U' ∩ χ.source ⊆ χ.source := inter_subset_right
    rintro γ hγ hγU ⟨δ, hδ, hδU, hδ0, hδ1⟩ ⟨η, hη, hηU, hη0, hη1⟩
    obtain ⟨hc, hv⟩ := hχ.isCurve_symm_comp (isKInvariant_kle _) hUs hγ hγU
    obtain ⟨hcδ, hvδ⟩ := hχ.isCurve_symm_comp (isKInvariant_klt _) hUs hδ hδU
    obtain ⟨hcη, hvη⟩ := hχ.isCurve_symm_comp (isKInvariant_klt _) hUs hη hηU
    obtain ⟨s, hs, hsT⟩ := hE (χ.symm ∘ γ) hc (fun t ht => (hv t ht).1.1) ⟨χ.symm ∘ δ, hcδ, fun t ht => (hvδ t ht).1.1, by simp [hδ0], by simp [hδ1, χ.left_inv hz]⟩
      ⟨χ.symm ∘ η, hcη, fun t ht => (hvη t ht).1.1, by simp [hη0, χ.left_inv hz], by simp [hη1]⟩
    exact ⟨s, hs, ⟨_, hsT, (hv s hs).2⟩⟩
  · refine key (fun T' a b c => hχ.isSpacelikeC1_image a b c) (fun T' O hO hT' => ?_) (hC1 ((hreg z hz).1 hs))
    exact IsSpacelikeC1.of_local fun w hw => ⟨O, hO, hw.2, T', hT', fun v hv => hv.1.1, fun v hv => ⟨hv.1, hv.2⟩⟩
  · refine key (fun T' a b c => isSpacelikeSmooth_image hχ a b c) (fun T' O hO hT' => ?_) (hsm ((hreg z hz).1 hs))
    exact IsSpacelikeSmooth.of_local fun w hw => ⟨O, hO, hw.2, T', hT', fun v hv => hv.1.1, fun v hv => ⟨hv.1, hv.2⟩⟩

end Transport

/-! ## 7. The cylindrical neighbourhoods of the vertex, with their shape and their slices -/

section Core

open GX.SingularChartStructure GX.SurgeryKey GX.AnnulusIso GX.SphHemiCone GX.EndsProjective GX.SurgeryExample GX.ParticleChart GX.SurgerySlice GX.AnnulusCollar GX.ConeSlice GX.ConeSliceSmooth GX.SmoothGraph GX.ConeValue
open GX.AnnulusNormalForm (leafSign)

universe u

variable {S : Type u} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {x : Susp S} {θ : ℝ} [hθ0 : Fact (0 < θ)] {t₀ δ R : ℝ} {Φ : offFutures B x → ParticleSpace θ}

/-- **A cylindrical neighbourhood `C₀ = {[q, r], r < ρ₀(q)}` of the vertex of `e(Σ)`, with its slices** `S₋⁰ = X false`, `S₊⁰ = X true`: it is star-shaped, corresponds by `Φ` to `{|t − t₀| < δ, σ < R}`; `S±⁰` are `C^∞` off the lines, correspond by `Φ` to `{t = t₀ ± δ}` off the open cones, and are the caps `{r = ρ₀}` in the open cones. -/
structure IsCore (B : LiftedSingularHSStructure S) (x : Susp S) (t₀ : ℝ) (Φ : offFutures B x → ParticleSpace θ) (δ R : ℝ) (ρ₀ : S → ℝ≥0) (X : Bool → Set (Susp S)) : Prop where
  star : IsStar B x t₀ Φ δ ρ₀
  cyl : IsSmoothCylindricalFor (B.kSuspStructure (-1)) (SurgeryCorollary.ownLt B) ℂ x {z | z.r < ρ₀ z.dir}
  tube : ∀ z : offFutures B x, (|(Φ z).1 - t₀| < δ ∧ rad (Φ z).2 < R) ↔ (z : Susp S).r < ρ₀ (z : Susp S).dir
  smooth : ∀ b, IsSmoothSpacelikeSurface (B.kSuspStructure (-1)) (X b)
  slice_off : ∀ b, ∀ z : offFutures B x, (z : Susp S) ∈ X b ↔ (Φ z).1 = t₀ + leafSign b * δ
  slice_cone : ∀ b, ∀ z, z ∉ offFutures B x → (z ∈ X b ↔ z ∈ B.causHull b ∧ z.r = ρ₀ z.dir)

/-- On the light cone of the vertex, a collar has `σ = ±(t − t₀)`, with the sign of the cone. -/
theorem collar_side {D : Set S} {Ψ : (insert x (suspCone D) : Set (Susp S)) → ParticleSpace θ} (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) (hx : x ∈ (Susp.O : Set (Susp S))) (h : IsKeyCollar B x t₀ D Ψ) (z : offFutures B x) {b : Bool}
    (hz : (z : Susp S) ∈ B.causHull b) : rad (Ψ ⟨z, h.subset z.2⟩).2 = leafSign b * ((Ψ ⟨z, h.subset z.2⟩).1 - t₀) := by
  have key := isKeyEmbedding_of_isKeyCollar hB hA hx h
  by_cases hzx : (z : Susp S) = x
  · rw [h.vertex _ hzx]; simp [rad_eq_zero.2 (rfl : (apex : SphHemiCone θ) = apex)]
  have hcl : (z : Susp S) ∈ closedCones B := (closedCones_iff hB hx).2 ⟨b, hz⟩
  have h1 : rad (Ψ ⟨z, h.subset z.2⟩).2 ≤ |(Ψ ⟨z, h.subset z.2⟩).1 - t₀| := (key.cone z).2 hcl
  have h2 : |(Ψ ⟨z, h.subset z.2⟩).1 - t₀| ≤ rad (Ψ ⟨z, h.subset z.2⟩).2 := by
    have : Ψ ⟨z, h.subset z.2⟩ ∈ (particleCones θ t₀)ᶜ := key.range ▸ mem_range_self z
    exact not_lt.1 this
  obtain ⟨b', h3, h4⟩ := exists_sign hB hA hx z.2 hcl hzx
  have hbb : b = b' := by
    by_contra hne
    exact hzx (Susp.eq_of_mem_O (mem_O_of_mem_causHull hz h3 hne) hx)
  subst hbb
  have h5 : (z : Susp S) ∈ suspCone D := (h.subset z.2).resolve_left hzx
  have h6 : (⟨z, h.subset z.2⟩ : (insert x (suspCone D) : Set (Susp S))) ∈ closure {w : (insert x (suspCone D) : Set (Susp S)) | (w : Susp S) ∈ suspCone (B.toSingular.hypPart b)} := by
    rw [_root_.mem_closure_iff]
    intro O hO hzO
    obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
    obtain ⟨w, ⟨w1, w2⟩, w3⟩ := _root_.mem_closure_iff.1 h4 _ (hO'.inter (SurgeryKey.isOpen_suspCone h.isOpen)) ⟨hzO, h5⟩
    exact ⟨⟨w, Or.inr w2⟩, w1, w3⟩
  have h7 : 0 ≤ leafSign b * ((Ψ ⟨z, h.subset z.2⟩).1 - t₀) := by
    have hc : Continuous fun w : (insert x (suspCone D) : Set (Susp S)) => leafSign b * ((Ψ w).1 - t₀) := continuous_const.mul ((continuous_fst.comp h.emb.embedding.continuous).sub continuous_const)
    have := map_mem_closure hc h6 (t := Ici 0) fun w hw => by
      have hw : (w : Susp S) ∈ suspCone (B.toSingular.hypPart b) := hw
      show 0 ≤ leafSign b * ((Ψ w).1 - t₀)
      cases b
      · have := (h.past w).2 (by rw [LiftedSingularHSStructure.ownChronPast_vertex hB hx]; exact hw)
        simp only [leafSign, cond_false]; linarith [rad_nonneg (Ψ w).2]
      · have := (h.future w).2 (by rw [LiftedSingularHSStructure.ownChronFuture_vertex hB hx]; exact hw)
        simp only [leafSign, cond_true]; linarith [rad_nonneg (Ψ w).2]
    rwa [isClosed_Ici.closure_eq] at this
  have h8 : |(Ψ ⟨z, h.subset z.2⟩).1 - t₀| = leafSign b * ((Ψ ⟨z, h.subset z.2⟩).1 - t₀) := by rw [← ConeSlice.abs_leafSign_mul b, abs_of_nonneg h7]
  rw [← h8]; exact le_antisymm h1 h2

theorem eq_not_of_ne {b b' : Bool} (h : b' ≠ b) : b' = !b := by cases b <;> cases b' <;> simp_all

/-- In the open cones the slice of sign `b` is the cap `{r = ρ₀}` of sign `b`. -/
theorem mem_slice_iff_cap [CompactSpace S] {D K : Set S} {Ψ : (insert x (suspCone D) : Set (Susp S)) → ParticleSpace θ} {ω : S → Causal.Minkowski 2} {P : S × ℝ≥0 → ParticleSpace θ} {T' c σ₁ σ₂ : ℝ} {F : ℝ → ℝ} {ρ₀ : S → ℝ≥0} (hB : IsLiftedSingularHSSurface S B) (hx : x ∈ (Susp.O : Set (Susp S)))
    (hfr : IsFrame B t₀ ω D K P T') (hω : B.IsRayDir ω) (hc : IsCut T' c δ σ₁ σ₂ R F) (hcs : IsConeSlice B x t₀ D Ψ δ R (slice B t₀ ω D K P c F false) (slice B t₀ ω D K P c F true) (core B t₀ ω D K P c R F (· < ·))) (r2 : ∀ q, 0 < ρ₀ q)
    (r3 : ∀ q r, Susp.mk (q, r) ∈ core B t₀ ω D K P c R F (· < ·) ↔ r < ρ₀ q) (r4 : ∀ q r, Susp.mk (q, r) ∈ core B t₀ ω D K P c R F (· ≤ ·) ↔ r ≤ ρ₀ q) (b : Bool) {z : Susp S} (hz : z ∉ offFutures B x) :
    z ∈ slice B t₀ ω D K P c F b ↔ z ∈ B.causHull b ∧ z.r = ρ₀ z.dir := by
  have hfro := (frontier_star (isOpen_core hfr hω hc hB) (isClosed_core hfr hω hc hB) r2 r3 r4).2
  have hz' : z ∈ B.ownChronFuture (-1) x ∪ B.ownChronPast (-1) x := by_contra hz
  have hpart : ∃ b', z ∈ suspCone (B.toSingular.hypPart b') := by
    rcases hz' with k | k
    · rw [LiftedSingularHSStructure.ownChronFuture_vertex hB hx] at k; exact ⟨_, k⟩
    · rw [LiftedSingularHSStructure.ownChronPast_vertex hB hx] at k; exact ⟨_, k⟩
  obtain ⟨b', hb'⟩ := hpart
  obtain ⟨hr, hd⟩ := LiftedSingularHSStructure.mem_suspCone_iff.1 hb'
  have hO : z ∉ (Susp.O : Set (Susp S)) := Susp.notMem_O_iff.2 hr
  have hfz : z ∈ frontier (core B t₀ ω D K P c R F (· < ·)) ↔ z.r = ρ₀ z.dir := by
    rw [hfro, Set.mem_sdiff]
    conv_lhs => rw [← Susp.mk_dir_r z, r3, r4]
    exact ⟨fun h => le_antisymm h.1 (not_lt.1 h.2), fun h => ⟨h.le, fun k => (ne_of_lt k) h⟩⟩
  have hcap : ∀ {b}, z ∈ suspCone (B.toSingular.hypPart b) → (z ∈ slice B t₀ ω D K P c F b ↔ z ∈ frontier (core B t₀ ω D K P c R F (· < ·))) := fun {b} hb => by
    cases b
    · have e := Set.ext_iff.1 hcs.cap_past z
      rw [LiftedSingularHSStructure.ownChronPast_vertex hB hx] at e
      exact ⟨fun k => (e.1 ⟨hb, k⟩).1, fun k => (e.2 ⟨k, hb⟩).2⟩
    · have e := Set.ext_iff.1 hcs.cap_future z
      rw [LiftedSingularHSStructure.ownChronFuture_vertex hB hx] at e
      exact ⟨fun k => (e.1 ⟨hb, k⟩).1, fun k => (e.2 ⟨k, hb⟩).2⟩
  have hhull : ∀ {b}, z ∈ B.causHull b → z.dir ∈ B.toSingular.hypPart b := fun {b} hb => by
    have hbb : b = b' := by
      by_contra hne
      exact hO (mem_O_of_mem_causHull hb (b' := b') (Or.inr (LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨hr, Or.inl hd⟩)) hne)
    rw [hbb]; exact hd
  constructor
  · intro hzX
    -- the slice of sign `b` is not in the cone of the other sign
    have hb : z.dir ∈ B.toSingular.hypPart b := by
      have hz3 : Susp.mk (z.dir, z.r) ∈ slice B t₀ ω D K P c F b := by rw [Susp.mk_dir_r]; exact hzX
      rcases N_or hfr z.dir with hq | hq
      · have h1 := (mem_slice_of_mem hfr hω hc hq).1 hz3
        have h2 := (hfr.abs_eq hq hd z.r).1
        by_contra hne
        have hbb : b' = !b := eq_not_of_ne fun k => hne (k ▸ hd)
        rw [hbb, leafSign_not, neg_mul, h1] at h2
        linarith [abs_nonneg ((P (z.dir, z.r)).1 - t₀), hc.F_pos (rad_nonneg (P (z.dir, z.r)).2)]
      · exact ((mem_slice_of_notMem hfr hω hc hq).1 hz3).1
    have hb2 : z ∈ suspCone (B.toSingular.hypPart b) := LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨hr, hb⟩
    exact ⟨Or.inr (LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨hr, Or.inl hb⟩), hfz.1 ((hcap hb2).1 hzX)⟩
  · rintro ⟨h1, h2⟩
    exact (hcap (LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨hr, hhull h1⟩)).2 (hfz.2 h2)

/-- **One `Φ` for the surgery and for the cylindrical neighbourhoods of the vertex**, `GX.SurgerySlice.exists_matched` with the shape of `C₀` and its slices. -/
theorem exists_cores (hB : IsLiftedSingularHSSurface S B) (hS : IsKeySphere B.toSingular θ) (hx : x ∈ (Susp.O : Set (Susp S))) (t₀ : ℝ) :
    ∃ Φ : offFutures B x → ParticleSpace θ, IsKeyEmbedding B x t₀ Φ ∧ ∀ O ∈ 𝓝 x, ∃ r₀, 0 < r₀ ∧ r₀ < Real.pi / 2 ∧ ∀ δ R, 0 < δ → δ < R → R ≤ r₀ → ∃ ρ₀ X, IsCore B x t₀ Φ δ R ρ₀ X ∧ {z : Susp S | z.r ≤ ρ₀ z.dir} ⊆ O := by
  have hA := hS.regular
  haveI : CompactSpace S := hA.sphere.some.symm.compactSpace
  obtain ⟨T, Hm, Hp, Cm, Cp, f, hP, hf, he, hθ⟩ := hS.angle
  obtain ⟨-, h0, h2⟩ := surgery_key_collar_value hA hP hf he hθ
  obtain ⟨⟨D, Ψ, k1, k2, k3, -⟩, -⟩ := h2 B rfl hB x hx t₀
  obtain ⟨ω, hω⟩ := LiftedSingularHSStructure.exists_isRayDir hB
  have hne : D.Nonempty := by obtain ⟨p, hp, h3⟩ := (hA.annulus hP).1.region; exact ⟨p, k1 (subset_closure (h3 ▸ mem_connectedComponentIn hp))⟩
  obtain ⟨K, T', hfr⟩ := exists_frame hB hx hne k2 k3 hω
  have key := isKeyEmbedding_of_isKeyCollar hB hA hx k2
  refine ⟨_, key, fun O hO => ?_⟩
  obtain ⟨c₀, hc₀, r₀, hr₀, hsub⟩ := exists_core_subset hB hx hω hfr hO
  refine ⟨min r₀ 1, lt_min hr₀ one_pos, (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three]), fun δ R d1 d2 d3 => ?_⟩
  obtain ⟨c, σ₁, σ₂, F, hcc, hF, hc⟩ := exists_isCut_smooth hfr.T_lt d1 d2 ((d3.trans (min_le_right _ _)).trans_lt (by linarith [Real.pi_gt_three])) hc₀
  have hcs := isSmoothConeSlice_of_cut hB hA hP hx hne k2 hω hfr hc hF
  obtain ⟨ρ₀, r1, r2, r3, r4⟩ := exists_core_radius hfr hω hc hB
  set P : S × ℝ≥0 → ParticleSpace θ := fun p => col Ψ (Susp.mk p) with hPdef
  have hU : {z : Susp S | z.r < ρ₀ z.dir} = core B t₀ ω D K P c R F (· < ·) := by
    ext z
    show z.r < ρ₀ z.dir ↔ _
    rw [← r3, Susp.mk_dir_r]
  have hK' : {z : Susp S | z.r ≤ ρ₀ z.dir} = core B t₀ ω D K P c R F (· ≤ ·) := by
    ext z
    show z.r ≤ ρ₀ z.dir ↔ _
    rw [← r4, Susp.mk_dir_r]
  let X : Bool → Set (Susp S) := fun b => slice B t₀ ω D K P c F b
  have htube : ∀ z : offFutures B x, (|(Ψ ⟨z, k2.subset z.2⟩).1 - t₀| < δ ∧ rad (Ψ ⟨z, k2.subset z.2⟩).2 < R) ↔ (z : Susp S).r < ρ₀ (z : Susp S).dir := fun z => by
    have e := Set.ext_iff.1 hcs.diff_eq z
    have hz : (z : Susp S) ∉ B.ownChronFuture (-1) x ∪ B.ownChronPast (-1) x := z.2
    rw [← hU] at e
    constructor
    · intro k; exact (e.2 ⟨⟨⟨z, k2.subset z.2⟩, k, rfl⟩, hz⟩).1
    · intro k
      obtain ⟨⟨y, k3, k4⟩, -⟩ := e.1 ⟨k, hz⟩
      have : y = ⟨z, k2.subset z.2⟩ := Subtype.ext k4
      rw [this] at k3; exact k3
  refine ⟨ρ₀, X, ⟨⟨r1, r2, fun z b hz => collar_side hB hA hx k2 z hz, fun z hz => ?_⟩, ?_, htube, fun b => ?_, fun b z => ?_, fun b z hz => ?_⟩, ?_⟩
  · -- on the light cone `σ = |t − t₀|`
    rw [← htube z]
    refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
    have : rad (Ψ ⟨z, k2.subset z.2⟩).2 ≤ |(Ψ ⟨z, k2.subset z.2⟩).1 - t₀| := (key.cone z).2 hz
    linarith
  · rw [hU]; exact SurgeryCorollary.isCylindricalWith_of_isConeSlice hcs.toIsConeSlice hcs.smooth_past hcs.smooth_future
  · cases b
    exacts [hcs.smooth_past, hcs.smooth_future]
  · have hz : (z : Susp S) ∉ B.ownChronFuture (-1) x ∪ B.ownChronPast (-1) x := z.2
    have key' : ∀ {Y : Set (Susp S)} {s : ℝ}, Y \ (B.ownChronFuture (-1) x ∪ B.ownChronPast (-1) x) = (Subtype.val '' (Ψ ⁻¹' {w | w.1 = s})) \ (B.ownChronFuture (-1) x ∪ B.ownChronPast (-1) x) → ((z : Susp S) ∈ Y ↔ (Ψ ⟨z, k2.subset z.2⟩).1 = s) := fun {Y s} e => by
      have e := Set.ext_iff.1 e z
      constructor
      · intro k
        obtain ⟨⟨y, k3, k4⟩, -⟩ := e.1 ⟨k, hz⟩
        have : y = ⟨z, k2.subset z.2⟩ := Subtype.ext k4
        rw [this] at k3; exact k3
      · intro k; exact (e.2 ⟨⟨⟨z, k2.subset z.2⟩, k, rfl⟩, hz⟩).1
    cases b
    · rw [show t₀ + leafSign false * δ = t₀ - δ by simp [leafSign, sub_eq_add_neg]]; exact key' hcs.past_diff
    · rw [show t₀ + leafSign true * δ = t₀ + δ by simp [leafSign]]; exact key' hcs.future_diff
  · exact mem_slice_iff_cap hB hx hfr hω hc hcs.toIsConeSlice r2 r3 r4 b hz
  · rw [hK']; exact hsub hc hcc (d3.trans (min_le_left _ _))

end Core

/-! ## 8. The slab in `M̂` -/

section Stage

open GX.SingularChartStructure GX.SurgeryKey GX.AnnulusIso GX.SphHemiCone GX.EndsProjective GX.SurgeryExample GX.ParticleChart GX.SurgerySlice GX.SliceFlat GX.SmoothGraph GX.SmoothSlices GX.CylindricalRetract GX.AcausalSlice
open GX.AnnulusNormalForm (leafSign)

universe u v

/-- `{r ≤ ρ₀}` is compact, `Σ` being compact. -/
theorem isCompact_star {S : Type*} [TopologicalSpace S] [CompactSpace S] {ρ₀ : S → ℝ≥0} (hρ : Continuous ρ₀) : IsCompact {z : Susp S | z.r ≤ ρ₀ z.dir} := by
  obtain ⟨m, hm⟩ := (isCompact_range hρ).bddAbove
  have : {z : Susp S | z.r ≤ ρ₀ z.dir} = Susp.mk '' {p : S × ℝ≥0 | p ∈ univ ×ˢ Icc 0 m ∧ p.2 ≤ ρ₀ p.1} := by
    ext z
    constructor
    · intro hz; exact ⟨(z.dir, z.r), ⟨⟨trivial, zero_le, hz.trans (hm (mem_range_self _))⟩, hz⟩, Susp.mk_dir_r z⟩
    · rintro ⟨⟨q, r⟩, ⟨-, h⟩, rfl⟩
      rcases eq_zero_or_pos r with rfl | hr
      · exact (zero_le : (0 : ℝ≥0) ≤ _)
      · show r ≤ ρ₀ (Susp.mk (q, r)).dir; rw [Susp.dir_mk_of_pos hr]; exact h
  rw [this]
  exact ((isCompact_univ.prod isCompact_Icc).inter_right (isClosed_le continuous_snd (hρ.comp continuous_fst))).image Susp.continuous_mk

variable {M : Type u} [TopologicalSpace M] {S : Type v} [TopologicalSpace S] {𝓐 : SingularKStructure (-1) M} {p₀ : M} {B : LiftedSingularHSStructure S} {φ : OpenPartialHomeomorph M (Susp S)} {θ : ℝ} [hθ0 : Fact (0 < θ)] {t₀ δ R : ℝ}

section Pull

variable {N : Type*} [TopologicalSpace N] {A₀ : SingularKStructure (-1) N} {ψ : OpenPartialHomeomorph N (ParticleSpace θ)} {Φ : offFutures B (φ p₀) → ParticleSpace θ} {C₁ M₁ : Opens M} {hp₁ : p₀ ∈ M₁} {Ψ : offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩) → N}
  {E : Susp S → ParticleSpace θ} {ρ₀ : S → ℝ≥0} {X : Bool → Set (Susp S)} {N₀ : Set N} {Y : Bool → Set N}

/-- The part of `M̂` that corresponds by `Λ` to a part `T` of `N`. -/
def pulled (Λ : underCaps ψ t₀ δ → M₁) (T : Set N) : Set M := {y | ∃ w : underCaps ψ t₀ δ, (w : N) ∈ T ∧ (Λ w : M) = y}

omit hθ0 in
theorem nonempty_pulled_homeo {Λ : underCaps ψ t₀ δ → M₁} (hΛ : IsClosedEmbedding Λ) {T : Set N} (hT : T ⊆ underCaps ψ t₀ δ) : Nonempty (pulled Λ T ≃ₜ T) := by
  have hι : IsEmbedding fun w => (Λ w : M) := IsEmbedding.subtypeVal.comp hΛ.isEmbedding
  let j : T → underCaps ψ t₀ δ := inclusion hT
  have hj : IsEmbedding fun t : T => (Λ (j t) : M) := hι.comp (IsEmbedding.inclusion hT)
  have e : range (fun t : T => (Λ (j t) : M)) = pulled Λ T := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨j t, t.2, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨⟨w, hw⟩, rfl⟩
  exact ⟨(hj.toHomeomorph.trans (Homeomorph.setCongr e)).symm⟩

/-- **The data of one step**: the relation `IsSurgery` between `N` and the open set `M₁` of `M̂`, a neighbourhood `C₀` of the vertex under the caps, its change of the cones `E`, the embedding `Λ`, and an open set `N₀` of `N` under the caps with its two boundary parts `Y b`, flat near `p`. -/
structure IsStep (𝓐 : SingularKStructure (-1) M) (A₀ : SingularKStructure (-1) N) (ψ : OpenPartialHomeomorph N (ParticleSpace θ)) (B : LiftedSingularHSStructure S) (Φ : offFutures B (φ p₀) → ParticleSpace θ) (Ψ : offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩) → N) (t₀ δ R : ℝ)
    (E : Susp S → ParticleSpace θ) (ρ₀ : S → ℝ≥0) (X : Bool → Set (Susp S)) (N₀ : Set N) (Y : Bool → Set N) (Λ : underCaps ψ t₀ δ → M₁) : Prop where
  hB : IsLiftedSingularHSSurface S B
  hA : IsRegularSphere B.toSingular
  hx : φ p₀ ∈ (Susp.O : Set (Susp S))
  hφ : 𝓐.IsIso (B.kSuspStructure (-1)) φ
  subφ : (C₁ : Set M) ⊆ φ.source
  surg : IsSurgery A₀ ψ (𝓐.restrictOpens M₁) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩) B (φ p₀) t₀ Φ Ψ
  C_sub : C₁ ≤ M₁
  δpos : 0 < δ
  δR : δ < R
  core : IsCore B (φ p₀) t₀ Φ δ R ρ₀ X
  small : {z : Susp S | z.r ≤ ρ₀ z.dir} ⊆ φ '' C₁
  change : IsConeChange B (φ p₀) t₀ Φ δ ρ₀ E
  emb : IsClosedEmbedding Λ
  mem_range : ∀ y, y ∈ range Λ ↔ (y ∈ offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩) ∨ (y ∈ (localChart φ C₁ M₁ ⟨p₀, hp₁⟩).source ∧ (φ y).r ≤ ρ₀ (φ y).dir))
  map_off : ∀ y k, Λ ⟨Ψ y, k⟩ = y
  map_cone : ∀ z, z ∈ closedCones B → z.r ≤ ρ₀ z.dir → ∀ k : ψ.symm (E z) ∈ underCaps ψ t₀ δ, Λ ⟨ψ.symm (E z), k⟩ = (localChart φ C₁ M₁ ⟨p₀, hp₁⟩).symm z
  isOpen : IsOpen N₀
  tube : particleTube ψ t₀ δ R ⊆ N₀
  frontier_eq : frontier N₀ = Y false ∪ Y true
  flat : ∀ w : ParticleSpace θ, |w.1 - t₀| < R + δ → rad w.2 < R + δ → w ∈ ψ.target ∧ ∀ b, (ψ.symm w ∈ Y b ↔ w.1 = t₀ + leafSign b * δ)
  under : ∀ z ∈ closure N₀, z ∈ ψ.source → ψ z ∈ closedParticleCones θ t₀ → |(ψ z).1 - t₀| ≤ δ

namespace IsStep

variable {Λ : underCaps ψ t₀ δ → M₁} (h : IsStep 𝓐 A₀ ψ B Φ Ψ t₀ δ R E ρ₀ X N₀ Y Λ)
include h

theorem source_iff (y : M₁) : y ∈ (localChart φ C₁ M₁ ⟨p₀, hp₁⟩).source ↔ (y : M) ∈ C₁ := mem_localChart_source h.subφ

theorem closure_subset : closure N₀ ⊆ underCaps ψ t₀ δ := fun z hz h1 h2 => h.under z hz h1 (particleCones_subset θ t₀ h2)

theorem Y_subset (b : Bool) : Y b ⊆ closure N₀ := by
  refine Subset.trans ?_ frontier_subset_closure
  rw [h.frontier_eq]; cases b; exacts [subset_union_left, subset_union_right]

theorem Y_disjoint (b : Bool) : Disjoint (Y b) N₀ := by
  refine Disjoint.mono_left (?_ : Y b ⊆ frontier N₀) ?_
  · rw [h.frontier_eq]; cases b; exacts [subset_union_left, subset_union_right]
  · rw [h.isOpen.frontier_eq]; exact disjoint_sdiff_left

/-- In `N₀` the closed cones are under the caps. -/
theorem mem_tube {z : N} (hz : z ∈ N₀) (h1 : z ∈ ψ.source) (h2 : ψ z ∈ closedParticleCones θ t₀) : z ∈ particleTube ψ t₀ δ R ∧ |(ψ z).1 - t₀| < δ := by
  have h3 := h.under z (subset_closure hz) h1 h2
  have h2 : rad (ψ z).2 ≤ |(ψ z).1 - t₀| := h2
  have hR := h.δR
  have h0 := h.δpos
  have h4 : |(ψ z).1 - t₀| < δ := by
    refine lt_of_le_of_ne h3 fun e => ?_
    obtain ⟨b, -, h5⟩ := mem_signed h2
    rw [e] at h5
    have h6 := ((h.flat (ψ z) (by linarith) (by linarith)).2 b).2 (by
      rcases leafSign_cases b with k | k <;> rw [k] at h5 ⊢ <;> linarith)
    rw [ψ.left_inv h1] at h6
    exact disjoint_left.1 (h.Y_disjoint b) h6 hz
  exact ⟨⟨h1, h4, by linarith⟩, h4⟩

theorem reads (y : offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩)) (hy : ((y : M₁) : M) ∈ C₁) : Ψ y ∈ ψ.source ∧ ∃ k : φ (y : M₁) ∈ offFutures B (φ p₀), ψ (Ψ y) = Φ ⟨φ (y : M₁), k⟩ :=
  ⟨(h.surg.source_iff y).2 ((h.source_iff _).2 hy), h.surg.reads y ((h.source_iff _).2 hy)⟩

theorem off_underCaps (y : offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩)) : Ψ y ∈ underCaps ψ t₀ δ := fun h1 h2 => by
  have : Ψ y ∈ range Ψ := mem_range_self _
  rw [h.surg.range] at this
  exact absurd ⟨h1, h2⟩ this

/-- Off the open cones, `pulled` is read by `Ψ`. -/
theorem mem_pulled_off (y : offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩)) (T : Set N) : ((y : M₁) : M) ∈ pulled Λ T ↔ Ψ y ∈ T := by
  constructor
  · rintro ⟨w, hw, e⟩
    have h1 : Λ w = Λ ⟨Ψ y, h.off_underCaps y⟩ := by rw [h.map_off]; exact Subtype.ext e
    rw [h.emb.injective h1] at hw; exact hw
  · intro hy; exact ⟨⟨Ψ y, h.off_underCaps y⟩, hy, by rw [h.map_off]⟩

/-- A point of `C₁` in the closed cones is under the caps as soon as it is in `pulled`. -/
theorem mem_pulled_cone {y : M} (hy : y ∈ C₁) (hyM : y ∈ M₁) (hc : φ y ∈ closedCones B) (hoff : φ y ∉ offFutures B (φ p₀)) (T : Set N) : y ∈ pulled Λ T ↔ (φ y).r ≤ ρ₀ (φ y).dir ∧ ψ.symm (E (φ y)) ∈ T := by
  have hs : (⟨y, hyM⟩ : M₁) ∈ (localChart φ C₁ M₁ ⟨p₀, hp₁⟩).source := (h.source_iff _).2 hy
  have hn : (⟨y, hyM⟩ : M₁) ∉ offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩) := fun k => k ⟨hs, hoff⟩
  have hu : ∀ k : (φ y).r ≤ ρ₀ (φ y).dir, ψ.symm (E (φ y)) ∈ underCaps ψ t₀ δ := fun k h1 _ => by
    have h2 : E (φ y) ∈ conesTo θ t₀ δ := h.change.image_all h.hB h.hx ▸ ⟨_, ⟨hc, k⟩, rfl⟩
    have h3 := (h.flat (E (φ y)) (by linarith [h2.2, h.δR, h.δpos]) (by linarith [h2.1, h2.2, h.δR, h.δpos])).1
    rw [ψ.right_inv h3]; exact h2.2
  have hΛ : ∀ k : (φ y).r ≤ ρ₀ (φ y).dir, Λ ⟨ψ.symm (E (φ y)), hu k⟩ = ⟨y, hyM⟩ := fun k => by
    rw [h.map_cone _ hc k]; exact (localChart φ C₁ M₁ ⟨p₀, hp₁⟩).left_inv hs
  constructor
  · rintro ⟨w, hw, e⟩
    have e' : Λ w = ⟨y, hyM⟩ := Subtype.ext e
    have k := (((h.mem_range ⟨y, hyM⟩).1 ⟨w, e'⟩).resolve_left hn).2
    refine ⟨k, ?_⟩
    rw [← hΛ k] at e'
    rw [h.emb.injective e'] at hw; exact hw
  · rintro ⟨k, hT⟩; exact ⟨⟨_, hu k⟩, hT, by rw [hΛ k]⟩

theorem C_facts : IsOpen (φ.source ∩ φ ⁻¹' {z : Susp S | z.r < ρ₀ z.dir}) ∧ φ.source ∩ φ ⁻¹' {z : Susp S | z.r ≤ ρ₀ z.dir} ⊆ C₁ := by
  refine ⟨φ.isOpen_inter_preimage h.core.cyl.1, fun y hy => ?_⟩
  obtain ⟨y', hy', e⟩ := h.small hy.2
  exact φ.injOn (h.subφ hy') hy.1 e ▸ hy'

theorem cone_height {z : Susp S} (hc : z ∈ closedCones B) (hz : z.r ≤ ρ₀ z.dir) : E z ∈ ψ.target ∧ rad (E z).2 ≤ |(E z).1 - t₀| ∧ |(E z).1 - t₀| ≤ δ ∧ (|(E z).1 - t₀| = δ ↔ z.r = ρ₀ z.dir) ∧ ∀ b, ((E z).1 = t₀ + leafSign b * δ ↔ z ∈ B.causHull b ∧ z.r = ρ₀ z.dir) := by
  have hd := h.δpos
  have hR := h.δR
  obtain ⟨b, hb⟩ := (closedCones_iff h.hB h.hx).1 hc
  have h1 : E z ∈ {w : ParticleSpace θ | rad w.2 ≤ leafSign b * (w.1 - t₀) ∧ leafSign b * (w.1 - t₀) ≤ δ} := h.change.image b ▸ ⟨z, ⟨hb, hz⟩, rfl⟩
  have e : |(E z).1 - t₀| = leafSign b * ((E z).1 - t₀) := by rw [← ConeSlice.abs_leafSign_mul b, abs_of_nonneg ((rad_nonneg _).trans h1.1)]
  have h2 := h.change.top b z ⟨hb, hz⟩
  refine ⟨(h.flat _ (by rw [e]; linarith [h1.2]) (by linarith [h1.1, h1.2])).1, e ▸ h1.1, e ▸ h1.2, e ▸ h2, fun b' => ⟨fun k => ?_, fun ⟨k1, k2⟩ => ?_⟩⟩
  · have h3 : (E z).1 - t₀ = leafSign b' * δ := by linarith
    have h4 := (rad_nonneg _).trans h1.1
    rw [h3] at h4 h2
    have hbb : b' = b := by
      by_contra hne
      have : leafSign b * (leafSign b' * δ) = -δ := by cases b <;> cases b' <;> simp_all [leafSign]
      linarith
    subst hbb
    exact ⟨hb, h2.1 (by rcases leafSign_cases b' with k | k <;> rw [k] <;> ring)⟩
  · have h3 := (h.change.top b' z ⟨k1, hz⟩).2 k2
    rcases leafSign_cases b' with k | k <;> rw [k] at h3 ⊢ <;> linarith

/-- **`N₀` corresponds to `C₂ = φ⁻¹{r < ρ₀}` and to `Ψ⁻¹(N₀)`**. -/
theorem mem_N₀_iff {y : M} (hyM : y ∈ M₁) : y ∈ pulled Λ N₀ ↔ y ∈ φ.source ∩ φ ⁻¹' {z : Susp S | z.r < ρ₀ z.dir} ∨ ∃ y' : offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩), ((y' : M₁) : M) = y ∧ Ψ y' ∈ N₀ := by
  constructor
  · intro hy
    by_cases k : (⟨y, hyM⟩ : M₁) ∈ offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩)
    · exact Or.inr ⟨⟨_, k⟩, rfl, (h.mem_pulled_off ⟨_, k⟩ N₀).1 hy⟩
    · have k' : (⟨y, hyM⟩ : M₁) ∈ (localChart φ C₁ M₁ ⟨p₀, hp₁⟩).source ∩ (localChart φ C₁ M₁ ⟨p₀, hp₁⟩) ⁻¹' (offFutures B (φ p₀))ᶜ := by_contra k
      have k1 := (h.source_iff _).1 k'.1
      have k2 : φ y ∉ offFutures B (φ p₀) := k'.2
      have k3 := compl_offFutures_subset h.hB h.hx k2
      obtain ⟨m1, m2⟩ := (h.mem_pulled_cone k1 hyM k3 k2 N₀).1 hy
      obtain ⟨e1, e2, e3, e4, -⟩ := h.cone_height k3 m1
      have m3 := (h.mem_tube m2 (ψ.map_target e1) (by rw [ψ.right_inv e1]; exact e2)).2
      rw [ψ.right_inv e1] at m3
      exact Or.inl ⟨h.subφ k1, lt_of_le_of_ne m1 fun k => m3.ne (e4.2 k)⟩
  · rintro (⟨h1, h2⟩ | ⟨y', rfl, hy'⟩)
    · have h2 : (φ y).r < ρ₀ (φ y).dir := h2
      have k1 : y ∈ C₁ := h.C_facts.2 ⟨h1, h2.le⟩
      by_cases k2 : φ y ∈ offFutures B (φ p₀)
      · have k : (⟨y, hyM⟩ : M₁) ∈ offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩) := fun k => k.2 k2
        obtain ⟨m1, k3, m2⟩ := h.reads ⟨_, k⟩ k1
        refine (h.mem_pulled_off ⟨_, k⟩ N₀).2 (h.tube ⟨m1, ?_⟩)
        rw [m2]; exact (h.core.tube ⟨φ y, k2⟩).2 h2
      · have k3 := compl_offFutures_subset h.hB h.hx k2
        obtain ⟨e1, e2, e3, e4, -⟩ := h.cone_height k3 h2.le
        refine (h.mem_pulled_cone k1 hyM k3 k2 N₀).2 ⟨h2.le, h.tube ⟨ψ.map_target e1, ?_⟩⟩
        have m3 : |(E (φ y)).1 - t₀| < δ := lt_of_le_of_ne e3 fun k => h2.ne (e4.1 k)
        rw [ψ.right_inv e1]; exact ⟨m3, by linarith [h.δR]⟩
    · exact (h.mem_pulled_off y' N₀).2 hy'

omit hθ0 h in
theorem pulled_subset (T : Set N) : pulled Λ T ⊆ M₁ := by rintro _ ⟨w, -, rfl⟩; exact (Λ w).2

/-- **`pulled N₀` is open.** -/
theorem isOpen_pulled : IsOpen (pulled Λ N₀) := by
  obtain ⟨Ξ, s1, s2, s3, s4⟩ := h.surg.exists_isIso h.hB h.hA h.hx
  have e : pulled Λ N₀ = (φ.source ∩ φ ⁻¹' {z : Susp S | z.r < ρ₀ z.dir}) ∪ Subtype.val '' (Ξ.source ∩ Ξ ⁻¹' N₀) := by
    ext y
    constructor
    · intro hy
      have hyM := pulled_subset _ hy
      rcases (h.mem_N₀_iff hyM).1 hy with k | ⟨y', rfl, hy'⟩
      · exact Or.inl k
      by_cases k : (y' : M₁) ∈ Ξ.source
      · exact Or.inr ⟨y', ⟨k, by rw [mem_preimage, s3 y' (s1 ▸ k)]; exact hy'⟩, rfl⟩
      · rw [s1, notMem_compl_iff] at k
        have k1 := (h.source_iff _).1 k.1
        obtain ⟨m1, k3, m2⟩ := h.reads y' k1
        have m3 : ψ (Ψ y') ∈ closedParticleCones θ t₀ := by rw [m2, h.surg.key.cone]; exact k.2
        have m4 := (h.mem_tube hy' m1 m3).1.2
        rw [m2] at m4
        exact Or.inl ⟨h.subφ k1, (h.core.tube ⟨_, k3⟩).1 m4⟩
    · rintro (hy | ⟨y', ⟨k1, k2⟩, rfl⟩)
      · exact (h.mem_N₀_iff (h.C_sub (h.C_facts.2 ⟨hy.1, (le_of_lt hy.2 : (φ y).r ≤ ρ₀ (φ y).dir)⟩))).2 (Or.inl hy)
      · have k3 := s1 ▸ k1
        have k4 : y' ∈ offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩) := mem_offCones_of h.hB h.hx k3
        rw [mem_preimage, s3 ⟨y', k4⟩ k3] at k2
        exact (h.mem_pulled_off ⟨y', k4⟩ N₀).2 k2
  rw [e]
  exact h.C_facts.1.union (M₁.isOpen.isOpenMap_subtype_val _ (Ξ.isOpen_inter_preimage h.isOpen))

theorem closure_N₀ : closure N₀ = N₀ ∪ (Y false ∪ Y true) := by rw [← h.frontier_eq, closure_eq_self_union_frontier]

omit hθ0 h in
theorem pulled_union (T T' : Set N) : pulled Λ (T ∪ T') = pulled Λ T ∪ pulled Λ T' := by
  ext y
  constructor
  · rintro ⟨w, k | k, rfl⟩
    exacts [Or.inl ⟨w, k, rfl⟩, Or.inr ⟨w, k, rfl⟩]
  · rintro (⟨w, k, rfl⟩ | ⟨w, k, rfl⟩)
    exacts [⟨w, Or.inl k, rfl⟩, ⟨w, Or.inr k, rfl⟩]

theorem pulled_disjoint {T T' : Set N} (hT : Disjoint T T') : Disjoint (pulled Λ T) (pulled Λ T') := disjoint_left.2 fun y hy hy' => by
  obtain ⟨w, k, rfl⟩ := hy
  obtain ⟨w', k', e⟩ := hy'
  rw [h.emb.injective (Subtype.ext e)] at k'
  exact disjoint_left.1 hT k k'

section Closed

variable [T2Space M] {G : Set M} (hG : IsClosed G) (hGM : G ⊆ M₁) (hin : ∀ y : offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩), Ψ y ∈ closure N₀ → ((y : M₁) : M) ∈ G)
include hG hGM hin

/-- What corresponds to a closed part of the closure of `N₀` is closed in `M̂`, the closure of `N₀` being away from the points at which `M₁` is not closed. -/
theorem isClosed_pulled {T : Set N} (hT : IsClosed T) (hTN : T ⊆ closure N₀) : IsClosed (pulled Λ T) := by
  haveI : CompactSpace S := h.hA.sphere.some.symm.compactSpace
  have hKs : {z : Susp S | z.r ≤ ρ₀ z.dir} ⊆ φ.symm.source := h.small.trans (by rintro _ ⟨y, hy, rfl⟩; exact φ.map_source (h.subφ hy))
  have hKc : IsClosed (φ.symm '' {z : Susp S | z.r ≤ ρ₀ z.dir}) := ((isCompact_star h.core.star.cont).image_of_continuousOn (φ.symm.continuousOn.mono hKs)).isClosed
  have hKM : φ.symm '' {z : Susp S | z.r ≤ ρ₀ z.dir} ⊆ M₁ := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, rfl⟩ := h.small hz
    rw [φ.left_inv (h.subφ hy)]; exact h.C_sub hy
  have e : pulled Λ T = (Subtype.val : M₁ → M) '' (Λ '' (Subtype.val ⁻¹' T)) := by
    ext y
    constructor
    · rintro ⟨w, k, rfl⟩; exact ⟨_, ⟨w, k, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w, k, rfl⟩, rfl⟩; exact ⟨w, k, rfl⟩
  rw [e]
  refine isClosed_image_val (O := G ∪ φ.symm '' {z : Susp S | z.r ≤ ρ₀ z.dir}) (by rw [(hG.union hKc).closure_eq]; exact union_subset hGM hKM) (h.emb.isClosedMap _ (hT.preimage continuous_subtype_val)) ?_
  rintro _ ⟨w, hw, rfl⟩
  rcases (h.mem_range (Λ w)).1 (mem_range_self w) with k | ⟨k1, k2⟩
  · refine Or.inl (hin ⟨_, k⟩ (hTN ?_))
    exact (h.mem_pulled_off ⟨_, k⟩ T).1 ⟨w, hw, rfl⟩
  · exact Or.inr ⟨_, k2, φ.left_inv (h.subφ ((h.source_iff _).1 k1))⟩

/-- **The frontier of `pulled N₀`** is what corresponds to the frontier of `N₀`. -/
theorem frontier_pulled : closure (pulled Λ N₀) = pulled Λ (closure N₀) ∧ frontier (pulled Λ N₀) = pulled Λ (Y false) ∪ pulled Λ (Y true) := by
  have hι : Continuous fun w => (Λ w : M) := continuous_subtype_val.comp h.emb.continuous
  have hsub : N₀ ⊆ underCaps ψ t₀ δ := subset_closure.trans h.closure_subset
  have e : closure (pulled Λ N₀) = pulled Λ (closure N₀) := by
    refine Subset.antisymm (closure_minimal ?_ (h.isClosed_pulled hG hGM hin isClosed_closure subset_rfl)) ?_
    · rintro _ ⟨w, k, rfl⟩; exact ⟨w, subset_closure k, rfl⟩
    · rintro _ ⟨w, k, rfl⟩
      have k1 : w ∈ closure (Subtype.val ⁻¹' N₀ : Set (underCaps ψ t₀ δ)) := by
        rw [closure_subtype, Subtype.image_preimage_coe, inter_eq_right.2 hsub]; exact k
      exact map_mem_closure (f := fun w : underCaps ψ t₀ δ => (Λ w : M)) hι k1 fun w hw => ⟨w, hw, rfl⟩
  refine ⟨e, ?_⟩
  rw [h.isOpen_pulled.frontier_eq, e, h.closure_N₀, pulled_union, union_sdiff_left, ← pulled_union]
  refine sdiff_eq_left.2 (h.pulled_disjoint ?_)
  exact Disjoint.union_left (h.Y_disjoint false) (h.Y_disjoint true)

end Closed

/-- **Near the caps `pulled (Y b)` is read in `e(Σ)` as the slice `X b` of `C₀`**. -/
theorem mem_pulled_Y_iff (b : Bool) {v : M} (hv : v ∈ C₁) (hn : ∀ k : φ v ∈ offFutures B (φ p₀), |(Φ ⟨φ v, k⟩).1 - t₀| < R + δ ∧ rad (Φ ⟨φ v, k⟩).2 < R + δ) : v ∈ pulled Λ (Y b) ↔ φ v ∈ X b := by
  have hvM := h.C_sub hv
  by_cases k2 : φ v ∈ offFutures B (φ p₀)
  · have k : (⟨v, hvM⟩ : M₁) ∈ offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩) := fun k => k.2 k2
    obtain ⟨m1, k3, m2⟩ := h.reads ⟨_, k⟩ hv
    have h1 := (h.flat _ (hn k3).1 (hn k3).2).2 b
    rw [← m2, ψ.left_inv m1, m2] at h1
    rw [h.core.slice_off b ⟨φ v, k2⟩]
    exact (h.mem_pulled_off ⟨_, k⟩ (Y b)).trans h1
  · have k3 := compl_offFutures_subset h.hB h.hx k2
    rw [h.mem_pulled_cone hv hvM k3 k2, h.core.slice_cone b _ k2]
    constructor
    · rintro ⟨m1, m2⟩
      obtain ⟨e1, e2, e3, -, e5⟩ := h.cone_height k3 m1
      exact (e5 b).1 (((h.flat _ (by linarith [h.δR, h.δpos]) (by linarith [h.δR, h.δpos])).2 b).1 m2)
    · rintro ⟨m1, m2⟩
      obtain ⟨e1, e2, e3, -, e5⟩ := h.cone_height k3 m2.le
      exact ⟨m2.le, ((h.flat _ (by linarith [h.δR, h.δpos]) (by linarith [h.δR, h.δpos])).2 b).2 ((e5 b).2 ⟨m1, m2⟩)⟩

/-- **The caps of `C₂`**, light cone included: a point of `φ⁻¹{r = ρ₀}` in the closed cone of sign `b` is in `pulled (Y b)`. -/
theorem cap_subset (b : Bool) {v : M} (hv : v ∈ φ.source) (hb : φ v ∈ B.causHull b) (hr : (φ v).r = ρ₀ (φ v).dir) : v ∈ pulled Λ (Y b) := by
  have hv1 : v ∈ C₁ := h.C_facts.2 ⟨hv, hr.le⟩
  have hhe : ∀ k : φ v ∈ offFutures B (φ p₀), leafSign b * ((Φ ⟨φ v, k⟩).1 - t₀) = δ := fun k => (h.core.star.height_le h.hB h.hA h.hx h.surg.key h.δpos (b := b) ⟨φ v, k⟩ ⟨hb, hr.le⟩).2.2 hr
  refine (h.mem_pulled_Y_iff b hv1 fun k => ?_).2 ?_
  · have h1 := h.core.star.side ⟨φ v, k⟩ b hb
    have h2 := hhe k
    rw [h2] at h1
    rw [← ConeSlice.abs_leafSign_mul b, h2, h1, abs_of_pos h.δpos]
    exact ⟨by linarith [h.δR, h.δpos], by linarith [h.δR, h.δpos]⟩
  · by_cases k : φ v ∈ offFutures B (φ p₀)
    · rw [h.core.slice_off b ⟨φ v, k⟩]
      have h2 := hhe k
      rcases leafSign_cases b with k | k <;> rw [k] at h2 ⊢ <;> linarith
    · exact (h.core.slice_cone b _ k).2 ⟨hb, hr⟩

/-- **The boundary parts of `pulled N₀` are smooth space-like surfaces of `M̂`**: off the closed cones they are the images of those of `N₀` by the isometry, near the closed caps those of the slices of `C₀`. -/
theorem smooth_pulled (b : Bool) (hY : IsSmoothSpacelikeSurface A₀ (Y b)) (hcl : IsClosed (pulled Λ (Y b))) : IsSmoothSpacelikeSurface 𝓐 (pulled Λ (Y b)) := by
  refine isSmoothSpacelikeSurface_of_clausesAt hcl fun y hy => ?_
  obtain ⟨Ξ, s1, s2, s3, s4⟩ := h.surg.exists_isIso h.hB h.hA h.hx
  have hyM := pulled_subset _ hy
  by_cases hyΞ : (⟨y, hyM⟩ : M₁) ∈ Ξ.source
  · -- off the closed cones
    have hoff : ∀ {v : M₁}, v ∈ Ξ.source → v ∈ offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩) := fun hv => mem_offCones_of h.hB h.hx (s1 ▸ hv)
    have hmem : ∀ v : M₁, v ∈ Ξ.source → ((v : M) ∈ pulled Λ (Y b) ↔ Ξ v ∈ Y b) := fun v hv => by
      rw [s3 ⟨v, hoff hv⟩ (s1 ▸ hv)]; exact h.mem_pulled_off ⟨v, hoff hv⟩ (Y b)
    let χ := Ξ.symm.trans (M₁.openPartialHomeomorphSubtypeCoe ⟨⟨p₀, hp₁⟩⟩)
    have hχ : A₀.IsIso 𝓐 χ := s4.symm.trans (𝓐.isIso_restrictOpens_incl M₁ ⟨⟨p₀, hp₁⟩⟩)
    have hχs : χ.source = Ξ.target := by
      rw [OpenPartialHomeomorph.trans_source, Opens.openPartialHomeomorphSubtypeCoe_source, preimage_univ, inter_univ]; rfl
    have hχv : ∀ v ∈ Ξ.source, χ (Ξ v) = (v : M) := fun v hv => by
      show ((Ξ.symm (Ξ v) : M₁) : M) = v; rw [Ξ.left_inv hv]
    have h1 := smoothClausesAt_image hχ (z := Ξ ⟨y, hyM⟩) (by rw [hχs]; exact Ξ.map_source hyΞ) ((hmem _ hyΞ).1 hy) (smoothClausesAt_of_smooth hY ((hmem _ hyΞ).1 hy))
    rw [hχv _ hyΞ] at h1
    refine smoothClausesAt_congr (M₁.isOpen.isOpenMap_subtype_val _ Ξ.open_source) ⟨_, hyΞ, rfl⟩ ?_ h1
    rintro _ ⟨v, hv, rfl⟩
    rw [hmem v hv]
    constructor
    · intro k; exact ⟨Ξ v, ⟨k, by rw [hχs]; exact Ξ.map_source hv⟩, hχv v hv⟩
    · rintro ⟨w, ⟨k1, k2⟩, e⟩
      rw [hχs] at k2
      have : Ξ.symm w = v := Subtype.ext e
      rw [← this, Ξ.right_inv k2]; exact k1
  · -- near the closed caps
    rw [s1, notMem_compl_iff] at hyΞ
    have hy1 := (h.source_iff _).1 hyΞ.1
    have hc : φ y ∈ closedCones B := hyΞ.2
    let Z : Set (Susp S) := Subtype.val '' {z : offFutures B (φ p₀) | ¬ (|(Φ z).1 - t₀| < R + δ ∧ rad (Φ z).2 < R + δ)}
    have hZ : IsClosed Z := by
      refine (GX.AnnulusCollar.isClosed_offFutures h.hB h.hA h.hx).isClosedEmbedding_subtypeVal.isClosedMap _ (IsOpen.isClosed_compl (s := {z : offFutures B (φ p₀) | |(Φ z).1 - t₀| < R + δ ∧ rad (Φ z).2 < R + δ}) ?_)
      have hΦ := h.surg.key.emb.embedding.continuous
      exact (isOpen_lt (continuous_abs.comp ((continuous_fst.comp hΦ).sub continuous_const)) continuous_const).inter (isOpen_lt (continuous_rad.comp (continuous_snd.comp hΦ)) continuous_const)
    have hZn : ∀ {z}, z ∉ Z → ∀ k : z ∈ offFutures B (φ p₀), |(Φ ⟨z, k⟩).1 - t₀| < R + δ ∧ rad (Φ ⟨z, k⟩).2 < R + δ := fun {z} hz k => by
      by_contra k'; exact hz ⟨⟨z, k⟩, k', rfl⟩
    have hyZ : φ y ∉ Z := by
      rintro ⟨z, hz, e⟩
      refine hz ?_
      have k : (⟨y, hyM⟩ : M₁) ∈ offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩) := fun k => k.2 (show φ y ∈ _ by rw [← e]; exact z.2)
      obtain ⟨m1, k3, m2⟩ := h.reads ⟨_, k⟩ hy1
      have m3 : (⟨φ y, k3⟩ : offFutures B (φ p₀)) = z := Subtype.ext e.symm
      have m4 : ψ (Ψ ⟨_, k⟩) ∈ closedParticleCones θ t₀ := by rw [m2, h.surg.key.cone]; exact hc
      have m5 := h.under _ (h.Y_subset b ((h.mem_pulled_off ⟨_, k⟩ (Y b)).1 hy)) m1 m4
      have m4 : rad (ψ (Ψ ⟨_, k⟩)).2 ≤ |(ψ (Ψ ⟨_, k⟩)).1 - t₀| := m4
      rw [m2, m3] at m4 m5
      exact ⟨by linarith [h.δR, h.δpos], by linarith [h.δR, h.δpos]⟩
    have hyX := (h.mem_pulled_Y_iff b hy1 (hZn hyZ)).1 hy
    have hys := h.subφ hy1
    have h1 := smoothClausesAt_image h.hφ.symm (z := φ y) (φ.map_source hys) hyX (smoothClausesAt_of_smooth (h.core.smooth b) hyX)
    rw [φ.left_inv hys] at h1
    refine smoothClausesAt_congr (U := C₁ ∩ (φ.source ∩ φ ⁻¹' Zᶜ)) (C₁.isOpen.inter (φ.isOpen_inter_preimage hZ.isOpen_compl)) ⟨hy1, hys, hyZ⟩ (fun v hv => ?_) h1
    rw [h.mem_pulled_Y_iff b hv.1 (hZn hv.2.2)]
    constructor
    · intro k; exact ⟨φ v, ⟨k, φ.map_source hv.2.1⟩, φ.left_inv hv.2.1⟩
    · rintro ⟨z, ⟨k1, k2⟩, rfl⟩; rw [φ.right_inv k2]; exact k1

end IsStep

end Pull

end Stage

/-! ### One step -/

section Step

open GX.SingularChartStructure GX.SurgeryKey GX.AnnulusIso GX.SphHemiCone GX.EndsProjective GX.SurgeryExample GX.ParticleChart GX.SurgerySlice GX.SliceFlat GX.SmoothGraph GX.SmoothSlices GX.CylindricalRetract GX.AcausalSlice
open GX.AnnulusNormalForm (leafSign)

universe u v w

variable {M : Type u} [TopologicalSpace M] {S : Type v} [TopologicalSpace S] {𝓐 : SingularKStructure (-1) M} {p₀ : M} {B : LiftedSingularHSStructure S} {φ : OpenPartialHomeomorph M (Susp S)} {θ : ℝ} [hθ0 : Fact (0 < θ)] {t₀ δ R : ℝ}
  {N : Type w} [TopologicalSpace N] {A₀ : SingularKStructure (-1) N} {ψ : OpenPartialHomeomorph N (ParticleSpace θ)} {Φ : offFutures B (φ p₀) → ParticleSpace θ} {C₁ M₁ : Opens M} {hp₁ : p₀ ∈ M₁} {Ψ : offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩) → N} {C : Causal.Causality N}

/-- The tube `{|t − t₀| < δ, σ < R}` of the chart `ψ`, as an open set. -/
def tubeOpens (ψ : OpenPartialHomeomorph N (ParticleSpace θ)) (t₀ δ R : ℝ) : Opens N :=
  ⟨particleTube ψ t₀ δ R, ψ.isOpen_inter_preimage (s := {w : ParticleSpace θ | |w.1 - t₀| < δ ∧ rad w.2 < R})
    ((isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const).inter (isOpen_lt (continuous_rad.comp continuous_snd) continuous_const))⟩

/-- **An open set `M₁` of `M̂` obtained by a surgery from a spacetime `N` with particles only, with a slice**: `S₁` is a closed, edgeless, acausal slice of `N` through `p`, with only `p` in the closed cones of `p` in `C`, and what corresponds to it is closed in `M̂`. -/
structure IsStage (𝓐 : SingularKStructure (-1) M) (φ : OpenPartialHomeomorph M (Susp S)) (B : LiftedSingularHSStructure S) (p₀ : M) (t₀ : ℝ) (Φ : offFutures B (φ p₀) → ParticleSpace θ) (C₁ M₁ : Opens M) (hp₁ : p₀ ∈ M₁) (A₀ : SingularKStructure (-1) N) (C : Causal.Causality N)
    (ψ : OpenPartialHomeomorph N (ParticleSpace θ)) (Ψ : offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩) → N) (S₁ : Set N) : Prop where
  surg : IsSurgery A₀ ψ (𝓐.restrictOpens M₁) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩) B (φ p₀) t₀ Φ Ψ
  memC : p₀ ∈ C₁
  C_sub : C₁ ≤ M₁
  subφ : (C₁ : Set M) ⊆ φ.source
  particle : A₀.IsParticleStructure
  caus : C.toPrecausality = A₀.precausality
  closed : IsClosed S₁
  edgeless : A₀.IsEdgeless S₁
  acausal : C.IsAcausal S₁
  mem : ψ.symm (t₀, apex) ∈ S₁
  cones : ∀ z ∈ S₁, z ∈ ψ.source → ψ z ∈ closedParticleCones θ t₀ → z = ψ.symm (t₀, apex)
  closed' : IsClosed {y : M | ∃ y' : offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩), ((y' : M₁) : M) = y ∧ Ψ y' ∈ S₁}

/-- **The slab of `M̂` and the slab of `N`** (l.3053–3059, l.3084–3088), for the sizes `δ`, `R`: `C = {|t − t₀| < δ, σ < R}` in the chart `ψ` of `N`, `C₂` in `M̂`.
* `slab`: in `N`, `C` is cylindrical at `p`, for the slices `S₋`, `S₊`, which are the frontier of the open `N₂ ≃ₜ T × ℝ`, `C ⊆ N₂`; `smooth_past`, `smooth_future`: they are `C^∞` off the lines;
* `mem`, `C_sub`, `closure_sub`, `cyl`: `C₂ ∋ p₀` is open, its closure is in the source of `φ`, and `φ(C₂)` is cylindrical about the vertex of `e(Σ)` for its own time-like curves, with slices `C^∞` off the lines;
* `homeo`, `frontier_eq`, `disjoint`, `smooth`, `homeo_slice`: `M₂ ⊇ C₂` is open, `≃ₜ T × ℝ`, its frontier is the union of the disjoint `S₋′ = Y false`, `S₊′ = Y true`, space-like surfaces of `M̂`, closed, `C^∞` off the lines, `≃ₜ T`;
* `caps`: `S₊′` contains the closed cap of `C₂` in the future of `p₀`, light cone included, `S₋′` that in the past. -/
structure IsSlabPair (T : Type*) [TopologicalSpace T] (𝓐 : SingularKStructure (-1) M) (φ : OpenPartialHomeomorph M (Susp S)) (B : LiftedSingularHSStructure S) (p₀ : M) (t₀ δ R : ℝ) (A₀ : SingularKStructure (-1) N) (C : Causal.Causality N) (ψ : OpenPartialHomeomorph N (ParticleSpace θ))
    (C₂ M₂ : Opens M) (N₂ : Opens N) (Sm Sp : Set N) (Y : Bool → Set M) : Prop where
  slab : IsSlabFor A₀ C T (ψ.symm (t₀, apex)) (tubeOpens ψ t₀ δ R) N₂ Sm Sp
  smooth_past : IsSmoothSpacelikeSurface A₀ Sm
  smooth_future : IsSmoothSpacelikeSurface A₀ Sp
  mem : p₀ ∈ C₂
  C_sub : C₂ ≤ M₂
  closure_sub : closure (C₂ : Set M) ⊆ φ.source
  cyl : IsSmoothCylindricalFor (B.kSuspStructure (-1)) (SurgeryCorollary.ownLt B) ℂ (φ p₀) (φ '' C₂)
  homeo : Nonempty (M₂ ≃ₜ T × ℝ)
  frontier_eq : frontier (M₂ : Set M) = Y false ∪ Y true
  disjoint : Disjoint (Y false) (Y true)
  smooth : ∀ b, IsSmoothSpacelikeSurface 𝓐 (Y b)
  homeo_slice : ∀ b, Nonempty (Y b ≃ₜ T)
  caps : ∀ b, frontier (C₂ : Set M) ∩ φ ⁻¹' B.causHull b ⊆ Y b

/-- The ingredients of one step: a flat slice `S'`, a closed set `G` of `M̂` that contains what is close to it, and for all small sizes the data `IsStep`, the slab in `N`. -/
theorem IsStage.exists_isStep [T2Space M] [NormalSpace M] [T2Space N] [SecondCountableTopology N] {S₁ : Set N} (st : IsStage 𝓐 φ B p₀ t₀ Φ C₁ M₁ hp₁ A₀ C ψ Ψ S₁) (hB : IsLiftedSingularHSSurface S B) (hS : IsKeySphere B.toSingular θ) (hx : φ p₀ ∈ (Susp.O : Set (Susp S))) (hφ : 𝓐.IsIso (B.kSuspStructure (-1)) φ)
    (hcores : ∀ O ∈ 𝓝 (φ p₀), ∃ r₀, 0 < r₀ ∧ r₀ < Real.pi / 2 ∧ ∀ δ R, 0 < δ → δ < R → R ≤ r₀ → ∃ ρ₀ X, IsCore B (φ p₀) t₀ Φ δ R ρ₀ X ∧ {z : Susp S | z.r ≤ ρ₀ z.dir} ⊆ O)
    {T : Type*} [TopologicalSpace T] (hT : Nonempty (S₁ ≃ₜ T)) {U : Set M} (hU : U ∈ 𝓝 p₀) :
    ∃ (S' : Set N) (G : Set M), IsSmoothSpacelikeSurface A₀ S' ∧ ψ.symm (t₀, apex) ∈ S' ∧ Nonempty (S' ≃ₜ T) ∧ (∃ k : S₁ ≃ₜ S', (⟨Subtype.val, continuous_subtype_val⟩ : C(S₁, N)).Homotopic ⟨fun z => k z, continuous_subtype_val.comp k.continuous⟩) ∧
      (∀ z ∈ S', z ∈ ψ.source → ψ z ∈ closedParticleCones θ t₀ → z = ψ.symm (t₀, apex)) ∧ IsClosed G ∧ G ⊆ M₁ ∧
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ δ R, 0 < δ → δ < R → R ≤ r₀ → ∃ (E : Susp S → ParticleSpace θ) (ρ₀ : S → ℝ≥0) (X : Bool → Set (Susp S)) (N₀ : Set N) (Y : Bool → Set N) (Λ : underCaps ψ t₀ δ → M₁),
        IsStep 𝓐 A₀ ψ B Φ Ψ t₀ δ R E ρ₀ X N₀ Y Λ ∧ IsSlabFor A₀ C T (ψ.symm (t₀, apex)) (particleTube ψ t₀ δ R) N₀ (Y false) (Y true) ∧ (∀ b, IsSmoothSpacelikeSurface A₀ (Y b)) ∧
          (∀ y : offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩), Ψ y ∈ closure N₀ → ((y : M₁) : M) ∈ G) ∧ S' ⊆ N₀ ∧ (∀ V : Opens N, (V : Set N) ⊆ N₀ → ∀ a ∈ S', ∀ b ∈ S', C.le V a b → a = b) ∧ {z : Susp S | z.r ≤ ρ₀ z.dir} ⊆ φ '' (C₁ ∩ interior U) ∧
          ∃ Θ : S' × ℝ → N, IsOpenEmbedding Θ ∧ (∀ z, Θ (z, 0) = z) ∧ Θ '' (univ ×ˢ Ioo (-1) 1) = N₀ ∧ IsClosed (Θ '' (univ ×ˢ Icc (-1) 1)) := by
  have hA := hS.regular
  haveI : CompactSpace S := hA.sphere.some.symm.compactSpace
  have h := st.surg
  have hs₁ : ∀ y : M₁, y ∈ (localChart φ C₁ M₁ ⟨p₀, hp₁⟩).source ↔ (y : M) ∈ C₁ := fun y => mem_localChart_source st.subφ
  set p := ψ.symm (t₀, apex) with hp
  have hpψ : p ∈ ψ.source := ψ.map_target h.mem
  have h0 : ψ p = (t₀, apex) := ψ.right_inv h.mem
  have hΨc : IsClosedEmbedding Ψ := ⟨h.emb.embedding, by rw [h.range]; exact (ψ.isOpen_inter_preimage (isOpen_particleCones θ t₀)).isClosed_compl⟩
  -- a neighbourhood of the slice of `M̂`, away from the points where `M₁` is not closed
  set Y₁ := {y : M | ∃ y' : offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩), ((y' : M₁) : M) = y ∧ Ψ y' ∈ S₁} with hY₁
  have hY₁M : Y₁ ⊆ M₁ := by rintro _ ⟨y', rfl, -⟩; exact (y' : M₁).2
  obtain ⟨V, hV, hYV, hVM⟩ := normal_exists_closure_subset st.closed' M₁.isOpen hY₁M
  let O : Set N := (Ψ '' {y | ((y : M₁) : M) ∉ V})ᶜ
  have hO : IsOpen O := (hΨc.isClosedMap _ ((hV.preimage (continuous_subtype_val.comp continuous_subtype_val)).isClosed_compl)).isOpen_compl
  have hSO : S₁ ⊆ O := by
    rintro z hz ⟨y, hy, rfl⟩; exact hy (hYV ⟨y, rfl, hz⟩)
  have hOV : ∀ y, Ψ y ∈ O → ((y : M₁) : M) ∈ V := fun y hy => by by_contra k; exact hy ⟨y, k, rfl⟩
  obtain ⟨S', s1, s2, s3, s4, sk, s5, r₁, s6, s7, s8⟩ := exists_flat_slab st.particle st.caus h.iso st.closed st.edgeless st.acausal hT st.mem hpψ h0 hO hSO Filter.univ_mem h.closed st.cones
  have hO₀ : φ '' (C₁ ∩ interior U) ∈ 𝓝 (φ p₀) := (φ.isOpen_image_of_subset_source (C₁.isOpen.inter isOpen_interior) (inter_subset_left.trans st.subφ)).mem_nhds ⟨p₀, ⟨st.memC, mem_interior_iff_mem_nhds.2 hU⟩, rfl⟩
  obtain ⟨r₂, c1, c2, c3⟩ := hcores _ hO₀
  refine ⟨S', closure V, s1, s2, s4, sk, s5, isClosed_closure, hVM, min r₁ r₂, lt_min s6 c1, fun δ R hδ hδR hR => ?_⟩
  obtain ⟨-, N₀, Sm, Sp, n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := s8 δ R hδ hδR (hR.trans (min_le_left _ _))
  obtain ⟨ρ₀, X, hc, hKO⟩ := c3 δ R hδ hδR (hR.trans (min_le_right _ _))
  have hδ1 : δ < Real.pi / 2 := by linarith [hR.trans (min_le_right _ _)]
  obtain ⟨E, hE⟩ := hc.star.exists_isConeChange hB hS hx h.key hδ hδ1
  have hsmall : {z : Susp S | z.r ≤ ρ₀ z.dir} ⊆ φ '' C₁ := hKO.trans (image_mono inter_subset_left)
  let Yn : Bool → Set N := fun b => cond b Sp Sm
  have hflat : ∀ w : ParticleSpace θ, |w.1 - t₀| < R + δ → rad w.2 < R + δ → w ∈ ψ.target ∧ ∀ b, (ψ.symm w ∈ Yn b ↔ w.1 = t₀ + leafSign b * δ) := fun w w1 w2 => by
    obtain ⟨e1, e2, e3⟩ := n7 w w1 w2
    refine ⟨e1, fun b => ?_⟩
    cases b
    · rw [show t₀ + leafSign false * δ = t₀ - δ by simp [leafSign, sub_eq_add_neg]]; exact e2
    · rw [show t₀ + leafSign true * δ = t₀ + δ by simp [leafSign]]; exact e3
  obtain ⟨Λ, l1, l2, l3, l4⟩ := exists_change h hB hA hx hE (δ := δ)
    (fun z _ hz => (mem_localChart_target (p := ⟨p₀, hp₁⟩) st.subφ st.C_sub).2 (hsmall hz))
    (fun w hw => (hflat w (by linarith [hw.2]) (by linarith [hw.1, hw.2])).1)
  have K : IsStep 𝓐 A₀ ψ B Φ Ψ t₀ δ R E ρ₀ X N₀ Yn Λ := ⟨hB, hA, hx, hφ, st.subφ, h, st.C_sub, hδ, hδR, hc, hsmall, hE, l1, l2, l3, l4, n1.isOpen, n1.subset, n1.frontier_eq, hflat, n8⟩
  have hin : ∀ y : offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩), Ψ y ∈ closure N₀ → ((y : M₁) : M) ∈ closure V := fun y hy => subset_closure (hOV y (n4 hy))
  exact ⟨E, ρ₀, X, N₀, Yn, Λ, K, n1, fun b => by cases b; exacts [n2, n3], hin, n5, n6, hKO, n9⟩

theorem mem_offCones_iff_of {C₂ M₂ : Opens M} {hp₂ : p₀ ∈ M₂} (hB : IsLiftedSingularHSSurface S B) (hx : φ p₀ ∈ (Susp.O : Set (Susp S))) (hφ₁ : (C₁ : Set M) ⊆ φ.source) (hC : C₂ ≤ C₁) (hM : M₂ ≤ M₁) (hcM : ∀ y ∈ M₂, y ∈ C₁ → φ y ∈ closedCones B → y ∈ C₂) (y : M₂) :
    y ∈ offCones B (φ p₀) (localChart φ C₂ M₂ ⟨p₀, hp₂⟩) ↔ (⟨y, hM y.2⟩ : M₁) ∈ offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩) := by
  have h1 := mem_localChart_source (φ := φ) (C₀ := C₁) (M' := M₁) (p := ⟨p₀, hp₁⟩) (y := ⟨y, hM y.2⟩) hφ₁
  have h2 := mem_localChart_source (φ := φ) (C₀ := C₂) (M' := M₂) (p := ⟨p₀, hp₂⟩) (y := y) ((show (C₂ : Set M) ⊆ C₁ from hC).trans hφ₁)
  exact not_congr ⟨fun k => ⟨h1.2 (hC (h2.1 k.1)), k.2⟩, fun k => ⟨h2.2 (hcM y y.2 (h1.1 k.1) (compl_offFutures_subset hB hx k.2)), k.2⟩⟩

section Conclude

variable {E : Susp S → ParticleSpace θ} {ρ₀ : S → ℝ≥0} {X : Bool → Set (Susp S)} {N₀ : Set N} {Y : Bool → Set N} {Λ : underCaps ψ t₀ δ → M₁}

/-- `C₂ = φ⁻¹{r < ρ₀}`. -/
def IsStep.C₂ (K : IsStep 𝓐 A₀ ψ B Φ Ψ t₀ δ R E ρ₀ X N₀ Y Λ) : Opens M := ⟨φ.source ∩ φ ⁻¹' {z : Susp S | z.r < ρ₀ z.dir}, K.C_facts.1⟩

/-- `M₂`, what corresponds to `N₀`. -/
def IsStep.M₂ (K : IsStep 𝓐 A₀ ψ B Φ Ψ t₀ δ R E ρ₀ X N₀ Y Λ) : Opens M := ⟨pulled Λ N₀, K.isOpen_pulled⟩

variable (K : IsStep 𝓐 A₀ ψ B Φ Ψ t₀ δ R E ρ₀ X N₀ Y Λ)
include K

theorem IsStep.C₂_le : K.C₂ ≤ C₁ := fun y hy => K.C_facts.2 ⟨hy.1, (le_of_lt hy.2 : (φ y).r ≤ ρ₀ (φ y).dir)⟩

theorem IsStep.C₂_le_M₂ : K.C₂ ≤ K.M₂ := fun _ hy => (K.mem_N₀_iff (K.C_sub (K.C₂_le hy))).2 (Or.inl hy)

theorem IsStep.M₂_le : K.M₂ ≤ M₁ := IsStep.pulled_subset N₀

theorem IsStep.mem_C₂ (hp : p₀ ∈ C₁) : p₀ ∈ K.C₂ := ⟨K.subφ hp, by show (φ p₀).r < _; rw [show (φ p₀).r = 0 from K.hx]; exact K.core.star.pos _⟩

theorem IsStep.tube_iff (y : offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩)) : Ψ y ∈ tubeOpens ψ t₀ δ R ↔ ((y : M₁) : M) ∈ K.C₂ := by
  constructor
  · intro hy
    have k1 := (K.source_iff _).1 ((K.surg.source_iff y).1 hy.1)
    obtain ⟨-, k2, k3⟩ := K.reads y k1
    have := hy.2
    rw [k3] at this
    exact ⟨K.subφ k1, (K.core.tube ⟨_, k2⟩).1 this⟩
  · intro hy
    obtain ⟨k1, k2, k3⟩ := K.reads y (K.C₂_le hy)
    exact ⟨k1, by rw [k3]; exact (K.core.tube ⟨_, k2⟩).2 hy.2⟩

theorem IsStep.cone_mem {y : M} (hy : y ∈ K.M₂) (hy1 : y ∈ C₁) (hyc : φ y ∈ closedCones B) : y ∈ K.C₂ := by
  rcases (K.mem_N₀_iff (K.M₂_le hy)).1 hy with k | ⟨y', rfl, hy'⟩
  · exact k
  · obtain ⟨k1, k2, k3⟩ := K.reads y' hy1
    exact (K.tube_iff y').1 (K.mem_tube hy' k1 (by rw [k3, K.surg.key.cone]; exact hyc)).1

theorem IsStep.p_mem_tube : ψ.symm (t₀, apex) ∈ tubeOpens ψ t₀ δ R := by
  have h0 : ψ (ψ.symm (t₀, apex)) = (t₀, apex) := ψ.right_inv K.surg.mem
  have hr : rad (apex : SphHemiCone θ) = 0 := rad_eq_zero.2 rfl
  refine ⟨ψ.map_target K.surg.mem, ?_⟩
  rw [h0]
  exact ⟨by show |t₀ - t₀| < δ; rw [sub_self, abs_zero]; exact K.δpos, by show rad apex < R; rw [hr]; exact K.δpos.trans K.δR⟩

/-- **The slab of `M̂`** from the data of a step. -/
theorem IsStep.isSlabPair [T2Space M] {T : Type*} [TopologicalSpace T] {G U : Set M} (hG : IsClosed G) (hGM : G ⊆ M₁) (hin : ∀ y : offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩), Ψ y ∈ closure N₀ → ((y : M₁) : M) ∈ G) (hp : p₀ ∈ C₁)
    (n1 : IsSlabFor A₀ C T (ψ.symm (t₀, apex)) (particleTube ψ t₀ δ R) N₀ (Y false) (Y true)) (hY : ∀ b, IsSmoothSpacelikeSurface A₀ (Y b)) (hKO : {z : Susp S | z.r ≤ ρ₀ z.dir} ⊆ φ '' (C₁ ∩ interior U)) :
    IsSlabPair T 𝓐 φ B p₀ t₀ δ R A₀ C ψ K.C₂ K.M₂ ⟨N₀, n1.isOpen⟩ (Y false) (Y true) (fun b => pulled Λ (Y b)) ∧ closure (K.C₂ : Set M) ⊆ U := by
  haveI : CompactSpace S := K.hA.sphere.some.symm.compactSpace
  have hKφ : {z : Susp S | z.r ≤ ρ₀ z.dir} ⊆ φ.symm.source := K.small.trans (by rintro _ ⟨y, hy, rfl⟩; exact φ.map_source (K.subφ hy))
  have hKc : IsClosed (φ.symm '' {z : Susp S | z.r ≤ ρ₀ z.dir}) := ((isCompact_star K.core.star.cont).image_of_continuousOn (φ.symm.continuousOn.mono hKφ)).isClosed
  have hclC : closure (K.C₂ : Set M) ⊆ φ.symm '' {z : Susp S | z.r ≤ ρ₀ z.dir} := closure_minimal (fun y hy => ⟨φ y, (le_of_lt hy.2 : (φ y).r ≤ ρ₀ (φ y).dir), φ.left_inv hy.1⟩) hKc
  have hclC' : ∀ y ∈ closure (K.C₂ : Set M), y ∈ C₁ ∧ y ∈ U ∧ (φ y).r ≤ ρ₀ (φ y).dir := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := hclC hy
    obtain ⟨y', ⟨k1, k2⟩, rfl⟩ := hKO hz
    rw [φ.left_inv (K.subφ k1)]; exact ⟨k1, interior_subset k2, hz⟩
  have himC : φ '' K.C₂ = {z : Susp S | z.r < ρ₀ z.dir} := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy.2
    · intro hz
      have hz : z.r < ρ₀ z.dir := hz
      obtain ⟨y, hy, rfl⟩ := K.small (show z ∈ {z : Susp S | z.r ≤ ρ₀ z.dir} from hz.le)
      exact ⟨y, ⟨K.subφ hy, hz⟩, rfl⟩
  have hsub : N₀ ⊆ underCaps ψ t₀ δ := subset_closure.trans K.closure_subset
  have hMh : Nonempty (K.M₂ ≃ₜ T × ℝ) := (nonempty_pulled_homeo K.emb hsub).elim fun e => n1.homeo.map e.trans
  refine ⟨⟨n1, hY false, hY true, K.mem_C₂ hp, K.C₂_le_M₂, fun y hy => K.subφ (hclC' y hy).1, himC ▸ K.core.cyl, hMh, (K.frontier_pulled hG hGM hin).2, K.pulled_disjoint n1.disjoint, fun b => K.smooth_pulled b (hY b) (K.isClosed_pulled hG hGM hin (hY b).1 (K.Y_subset b)), fun b => ?_, fun b y hy => ?_⟩, fun y hy => (hclC' y hy).2.1⟩
  · refine (nonempty_pulled_homeo K.emb ((K.Y_subset b).trans K.closure_subset)).elim fun e => ?_
    cases b; exacts [n1.homeo_past.map e.trans, n1.homeo_future.map e.trans]
  · obtain ⟨k1, k2, k3⟩ := hclC' y (frontier_subset_closure hy.1)
    refine K.cap_subset b (K.subφ k1) hy.2 (le_antisymm k3 (not_lt.1 fun k => ?_))
    have := hy.1
    rw [K.C₂.isOpen.frontier_eq] at this
    exact this.2 ⟨K.subφ k1, k⟩

/-- **The slab of `M̂` is obtained by the surgery from that of `N`**, with again a slice. -/
theorem IsStep.exists_isStage [T2Space M] {G : Set M} {S₁ S' : Set N} (st : IsStage 𝓐 φ B p₀ t₀ Φ C₁ M₁ hp₁ A₀ C ψ Ψ S₁) (hG : IsClosed G) (hGM : G ⊆ M₁) (hin : ∀ y : offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩), Ψ y ∈ closure N₀ → ((y : M₁) : M) ∈ G)
    (s1 : IsSmoothSpacelikeSurface A₀ S') (s2 : ψ.symm (t₀, apex) ∈ S') (s5 : ∀ z ∈ S', z ∈ ψ.source → ψ z ∈ closedParticleCones θ t₀ → z = ψ.symm (t₀, apex)) (n5 : S' ⊆ N₀) (n6 : ∀ V : Opens N, (V : Set N) ⊆ N₀ → ∀ a ∈ S', ∀ b ∈ S', C.le V a b → a = b) :
    ∃ (hp₂ : p₀ ∈ K.M₂) (hpN : ψ.symm (t₀, apex) ∈ (⟨N₀, K.isOpen⟩ : Opens N)) (Ψ₂ : offCones B (φ p₀) (localChart φ K.C₂ K.M₂ ⟨p₀, hp₂⟩) → (⟨N₀, K.isOpen⟩ : Opens N)),
      IsStage 𝓐 φ B p₀ t₀ Φ K.C₂ K.M₂ hp₂ (A₀.restrictOpens ⟨N₀, K.isOpen⟩) (sub C ⟨N₀, K.isOpen⟩) (subChart ψ (tubeOpens ψ t₀ δ R) ⟨N₀, K.isOpen⟩ ⟨_, hpN⟩) Ψ₂ (Subtype.val ⁻¹' S') ∧
        {y : M | ∃ y' : offCones B (φ p₀) (localChart φ K.C₂ K.M₂ ⟨p₀, hp₂⟩), ((y' : K.M₂) : M) = y ∧ (Ψ₂ y' : N) ∈ S'} = {y : M | ∃ y' : offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩), ((y' : M₁) : M) = y ∧ Ψ y' ∈ S'} := by
  have h := K.surg
  set p := ψ.symm (t₀, apex) with hp
  have h0 : ψ p = (t₀, apex) := ψ.right_inv h.mem
  have hpD := K.p_mem_tube
  have hpN : p ∈ (⟨N₀, K.isOpen⟩ : Opens N) := n5 s2
  have hpC := K.mem_C₂ st.memC
  have hDψ : (tubeOpens ψ t₀ δ R : Set N) ⊆ ψ.source := fun z hz => hz.1
  have hcM : ∀ y ∈ K.M₂, y ∈ C₁ → φ y ∈ closedCones B → y ∈ K.C₂ := fun y a b c => K.cone_mem a b c
  obtain ⟨Ψ₂, q1, q2⟩ := exists_restrict (𝓐 := 𝓐) (D := tubeOpens ψ t₀ δ R) (N₂ := ⟨N₀, K.isOpen⟩) (p := p) h K.hB K.hx K.hφ rfl K.subφ K.C₂_le K.C₂_le_M₂ K.M₂_le hpC hDψ K.tube
    hpD h0 K.tube_iff (fun y => (K.mem_pulled_off y N₀).symm) hcM (fun z hz k1 k2 => (K.mem_tube hz k1 k2).1)
  have hsurj := mem_offCones_iff_of (hp₁ := hp₁) (hp₂ := K.C₂_le_M₂ hpC) K.hB K.hx K.subφ K.C₂_le K.M₂_le hcM
  have hps : (subChart ψ (tubeOpens ψ t₀ δ R) ⟨N₀, K.isOpen⟩ ⟨p, hpN⟩).symm (t₀, apex) = ⟨p, hpN⟩ := by
    have k2 := (subChart ψ (tubeOpens ψ t₀ δ R) ⟨N₀, K.isOpen⟩ ⟨p, hpN⟩).left_inv ((mem_subChart_source (z := ⟨p, hpN⟩) hDψ).2 hpD)
    rwa [subChart_apply, h0] at k2
  have e : {y : M | ∃ y' : offCones B (φ p₀) (localChart φ K.C₂ K.M₂ ⟨p₀, K.C₂_le_M₂ hpC⟩), ((y' : K.M₂) : M) = y ∧ Ψ₂ y' ∈ (Subtype.val ⁻¹' S' : Set (⟨N₀, K.isOpen⟩ : Opens N))} = pulled Λ S' := by
    ext y
    constructor
    · rintro ⟨y', rfl, k⟩
      have k1 := (hsurj y').1 y'.2
      have k2 : (Ψ₂ y' : N) = Ψ ⟨_, k1⟩ := q2 y' ⟨_, k1⟩ rfl
      exact (K.mem_pulled_off ⟨_, k1⟩ S').2 (k2 ▸ k)
    · intro hy
      have hyM : y ∈ K.M₂ := by obtain ⟨w, hw, rfl⟩ := hy; exact ⟨w, n5 hw, rfl⟩
      have k1 : (⟨y, K.M₂_le hyM⟩ : M₁) ∈ offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩) := by
        by_contra k
        have k := not_not.1 k
        have k2 : y ∈ C₁ := (K.source_iff _).1 k.1
        have k4 : φ y ∉ offFutures B (φ p₀) := k.2
        have k3 : φ y ∈ closedCones B := compl_offFutures_subset K.hB K.hx k4
        obtain ⟨m1, m2⟩ := (K.mem_pulled_cone k2 (K.M₂_le hyM) k3 k4 S').1 hy
        obtain ⟨e1, e2, -⟩ := K.cone_height k3 m1
        have m3 := s5 _ m2 (ψ.map_target e1) (by rw [ψ.right_inv e1]; exact e2)
        have m4 : E (φ y) = (t₀, apex) := by rw [← h0, ← m3, ψ.right_inv e1]
        have m5 := (K.change.off _ k3 m1).2 k4
        rw [m4] at m5
        have m5 : rad (apex : SphHemiCone θ) < |t₀ - t₀| := m5
        rw [sub_self, abs_zero] at m5
        exact absurd m5 (not_lt.2 (rad_nonneg _))
      have k2 : (⟨y, hyM⟩ : K.M₂) ∈ offCones B (φ p₀) (localChart φ K.C₂ K.M₂ ⟨p₀, K.C₂_le_M₂ hpC⟩) := (hsurj _).2 k1
      have k3 : (Ψ₂ ⟨_, k2⟩ : N) = Ψ ⟨_, k1⟩ := q2 ⟨_, k2⟩ ⟨_, k1⟩ rfl
      exact ⟨⟨_, k2⟩, rfl, by rw [mem_preimage, k3]; exact (K.mem_pulled_off ⟨_, k1⟩ S').1 hy⟩
  have e' : pulled Λ S' = {y : M | ∃ y' : offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩), ((y' : M₁) : M) = y ∧ Ψ y' ∈ S'} := by
    ext y
    constructor
    · intro hy
      rw [← e] at hy
      obtain ⟨y', rfl, k⟩ := hy
      have k1 := (hsurj y').1 y'.2
      have k2 : (Ψ₂ y' : N) = Ψ ⟨_, k1⟩ := q2 y' ⟨_, k1⟩ rfl
      exact ⟨⟨_, k1⟩, rfl, k2 ▸ k⟩
    · rintro ⟨y', rfl, k⟩; exact (K.mem_pulled_off y' S').2 k
  refine ⟨K.C₂_le_M₂ hpC, hpN, Ψ₂, ⟨q1, hpC, K.C₂_le_M₂, fun y hy => hy.1, st.particle.restrictOpens, toPrecausality_restrict_toSubtype st.caus, s1.1.preimage continuous_subtype_val, isEdgeless_restrict n5 s1.2.1 ⟨⟨p, hpN⟩⟩, fun a ha b hb hab => Subtype.ext (n6 _ subset_rfl a ha b hb (sub_le_iff.1 hab)), ?_, fun z hz k1 k2 => ?_, ?_⟩, e.trans e'⟩
  · rw [hps]; exact s2
  · rw [hps]; exact Subtype.ext (s5 z hz ((mem_subChart_source hDψ).1 k1).1 k2)
  · rw [e]
    exact K.isClosed_pulled hG hGM hin s1.1 (n5.trans subset_closure)

end Conclude

end Step

/-! ## 9. The change of the cones, extended to larger ones -/

section Layer

/-- The half-cylinder `[0, 1] × 𝔻`; `{u = 0}` is its top, the points of norm `1` are the bottom and the side. -/
def layer : Set (ℝ × ℂ) := {P | 0 ≤ P.1 ∧ P.1 ≤ 1 ∧ ‖P.2‖ ≤ 1}

theorem norm_le_one_of_mem_layer {P : ℝ × ℂ} (hP : P ∈ layer) : ‖P‖ ≤ 1 := by
  rw [Prod.norm_def, max_le_iff, Real.norm_of_nonneg hP.1]; exact hP.2

theorem mem_layer {P : ℝ × ℂ} (h0 : 0 ≤ P.1) (h : ‖P‖ ≤ 1) : P ∈ layer := by
  rw [Prod.norm_def, max_le_iff, Real.norm_of_nonneg h0] at h; exact ⟨h0, h⟩

theorem isCompact_layer : IsCompact layer := by
  refine (isCompact_closedBall (0 : ℝ × ℂ) 1).of_isClosed_subset ?_ fun P hP => mem_closedBall_zero_iff.2 (norm_le_one_of_mem_layer hP)
  exact (isClosed_le continuous_const continuous_fst).inter ((isClosed_le continuous_fst continuous_const).inter (isClosed_le (continuous_norm.comp continuous_snd) continuous_const))

/-- A map of the bottom and the side, extended along the segments from the centre of the top. -/
def coneOff (f : ℝ × ℂ → ℝ × ℂ) (P : ℝ × ℂ) : ℝ × ℂ := ‖P‖ • f (‖P‖⁻¹ • P)

variable {f g : ℝ × ℂ → ℝ × ℂ}

theorem unit_mem {P : ℝ × ℂ} (hP : P ∈ layer) (h : P ≠ 0) : ‖P‖⁻¹ • P ∈ {Q | Q ∈ layer ∧ ‖Q‖ = 1} := by
  have h1 : ‖‖P‖⁻¹ • P‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
  exact ⟨mem_layer (mul_nonneg (inv_nonneg.2 (norm_nonneg _)) hP.1) h1.le, h1⟩

theorem coneOff_mem (hf : MapsTo f {Q | Q ∈ layer ∧ ‖Q‖ = 1} {Q | Q ∈ layer ∧ ‖Q‖ = 1}) {P : ℝ × ℂ} (hP : P ∈ layer) : coneOff f P ∈ layer ∧ ‖coneOff f P‖ = ‖P‖ := by
  by_cases h : P = 0
  · subst h; simp only [coneOff, norm_zero, zero_smul]; exact ⟨hP, trivial⟩
  · have h1 := hf (unit_mem hP h)
    have h2 : ‖coneOff f P‖ = ‖P‖ := by rw [coneOff, norm_smul, norm_norm, h1.2, mul_one]
    exact ⟨mem_layer (mul_nonneg (norm_nonneg _) h1.1.1) (h2 ▸ norm_le_one_of_mem_layer hP), h2⟩

theorem coneOff_comp (hf : MapsTo f {Q | Q ∈ layer ∧ ‖Q‖ = 1} {Q | Q ∈ layer ∧ ‖Q‖ = 1}) (hgf : ∀ Q, Q ∈ layer → ‖Q‖ = 1 → g (f Q) = Q) {P : ℝ × ℂ} (hP : P ∈ layer) : coneOff g (coneOff f P) = P := by
  by_cases h : P = 0
  · subst h; simp [coneOff]
  · have h1 := unit_mem hP h
    have h2 := (coneOff_mem hf hP).2
    have h3 : ‖P‖ ≠ 0 := norm_ne_zero_iff.2 h
    have h4 : coneOff g (coneOff f P) = ‖P‖ • g (‖P‖⁻¹ • coneOff f P) := by rw [coneOff, h2]
    rw [h4, coneOff, smul_smul, inv_mul_cancel₀ h3, one_smul, hgf _ h1.1 h1.2, smul_smul, mul_inv_cancel₀ h3, one_smul]

theorem coneOff_of_norm_eq_one {P : ℝ × ℂ} (h : ‖P‖ = 1) : coneOff f P = f P := by rw [coneOff, h, inv_one, one_smul, one_smul]

theorem continuousOn_coneOff (hf : MapsTo f {Q | Q ∈ layer ∧ ‖Q‖ = 1} {Q | Q ∈ layer ∧ ‖Q‖ = 1}) (hc : ContinuousOn f {Q | Q ∈ layer ∧ ‖Q‖ = 1}) : ContinuousOn (coneOff f) layer := by
  intro P hP
  by_cases h : P = 0
  · subst h
    have e : coneOff f 0 = 0 := by simp [coneOff]
    rw [ContinuousWithinAt, e]
    refine squeeze_zero_norm' (a := fun Q => ‖Q‖) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with Q hQ using (coneOff_mem hf hQ).2.le
    · have := (continuous_norm (E := ℝ × ℂ)).tendsto 0
      rw [norm_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  · refine continuous_norm.continuousWithinAt.smul ?_
    have h1 : ContinuousWithinAt (fun Q : ℝ × ℂ => ‖Q‖⁻¹ • Q) layer P := ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 h)).smul continuousAt_id).continuousWithinAt
    refine (hc _ (unit_mem hP h)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h)] with Q hQ hQ' using unit_mem hQ hQ'

/-- **An embedding of the bottom and the side of a cylinder extends to the cylinder**, the top going to the top if its edge does. -/
theorem exists_extension_layer {K P : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace P] [T2Space P] {κ : K → ℝ × ℂ} (hκ : Continuous κ) (hκi : Function.Injective κ) (hκr : range κ = layer)
    {π : ℝ × ℂ → P} (hπ : ContinuousOn π layer) (hπi : InjOn π layer) {Φ : {k : K // ‖κ k‖ = 1} → P} (hΦ : Continuous Φ) (hΦi : Function.Injective Φ)
    (hΦr : range Φ = π '' {Q | Q ∈ layer ∧ ‖Q‖ = 1}) (htop : ∀ k : {k : K // ‖κ k‖ = 1}, (κ k).1 = 0 ↔ Φ k ∈ π '' {Q | Q ∈ layer ∧ Q.1 = 0}) :
    ∃ E : K → P, Continuous E ∧ Function.Injective E ∧ range E = π '' layer ∧ (∀ k : {k : K // ‖κ k‖ = 1}, E k = Φ k) ∧ ∀ k, (κ k).1 = 0 ↔ E k ∈ π '' {Q | Q ∈ layer ∧ Q.1 = 0} := by
  set L : Set (ℝ × ℂ) := {Q | Q ∈ layer ∧ ‖Q‖ = 1} with hL
  have hLc : IsCompact L := isCompact_layer.inter_right (isClosed_eq continuous_norm continuous_const)
  haveI : CompactSpace L := isCompact_iff_compactSpace.1 hLc
  have hKm : ∀ k, κ k ∈ layer := fun k => hκr ▸ mem_range_self k
  haveI : CompactSpace {k : K // ‖κ k‖ = 1} := isCompact_iff_compactSpace.1 (isClosed_eq (by fun_prop) (by fun_prop)).isCompact
  let α₀ : {k : K // ‖κ k‖ = 1} ≃ L := Equiv.ofBijective (fun k => ⟨κ k, hKm k, k.2⟩) ⟨fun k k' h => Subtype.ext (hκi (congrArg Subtype.val h)), fun Q => by
    obtain ⟨k, hk⟩ : (Q : ℝ × ℂ) ∈ range κ := by rw [hκr]; exact Q.2.1
    exact ⟨⟨k, by rw [hk]; exact Q.2.2⟩, Subtype.ext hk⟩⟩
  have hαc : Continuous α₀ := Continuous.subtype_mk (by fun_prop) _
  let α := hαc.homeoOfEquivCompactToT2
  let β₀ : L ≃ range Φ := Equiv.ofBijective (fun Q => ⟨π Q, by rw [hΦr]; exact ⟨_, Q.2, rfl⟩⟩) ⟨fun Q Q' h => Subtype.ext (hπi Q.2.1 Q'.2.1 (congrArg Subtype.val h)), fun w => by
    obtain ⟨Q, h1, h2⟩ : (w : P) ∈ π '' L := hΦr ▸ w.2
    exact ⟨⟨Q, h1⟩, Subtype.ext h2⟩⟩
  have hβc : Continuous β₀ := Continuous.subtype_mk (hπ.comp_continuous continuous_subtype_val fun Q : L => Q.2.1) _
  let β := hβc.homeoOfEquivCompactToT2
  let γ : {k : K // ‖κ k‖ = 1} ≃ₜ range Φ := (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective Φ hΦi) (hΦ.subtype_mk _))
  let F : L ≃ₜ L := α.symm.trans (γ.trans β.symm)
  have hF : ∀ k, π (F (α k)) = Φ k := fun k => by
    have h1 : β (F (α k)) = γ k := by simp [F]
    exact congrArg Subtype.val h1
  classical
  let f : ℝ × ℂ → ℝ × ℂ := fun v => if h : v ∈ L then F ⟨v, h⟩ else 0
  let f' : ℝ × ℂ → ℝ × ℂ := fun v => if h : v ∈ L then F.symm ⟨v, h⟩ else 0
  have ef : ∀ v (h : v ∈ L), f v = F ⟨v, h⟩ := fun v h => dif_pos h
  have ef' : ∀ v (h : v ∈ L), f' v = F.symm ⟨v, h⟩ := fun v h => dif_pos h
  have mf : MapsTo f L L := fun v h => by rw [ef v h]; exact (F _).2
  have mf' : MapsTo f' L L := fun v h => by rw [ef' v h]; exact (F.symm _).2
  have cf : ContinuousOn f L := by
    rw [continuousOn_iff_continuous_restrict]
    convert continuous_subtype_val.comp F.continuous using 1
    funext v; exact ef v v.2
  have i1 : ∀ v, v ∈ layer → ‖v‖ = 1 → f' (f v) = v := fun v a b => by
    rw [ef v ⟨a, b⟩, ef' _ (F ⟨v, a, b⟩).2]; simp
  have i2 : ∀ v, v ∈ layer → ‖v‖ = 1 → f (f' v) = v := fun v a b => by
    rw [ef' v ⟨a, b⟩, ef _ (F.symm ⟨v, a, b⟩).2]; simp
  have hfk : ∀ k : {k : K // ‖κ k‖ = 1}, π (coneOff f (κ k)) = Φ k := fun k => by
    rw [coneOff_of_norm_eq_one k.2, ef _ ⟨hKm k, k.2⟩]; exact hF k
  have hn : ∀ v ∈ L, (f v).1 = 0 ↔ v.1 = 0 := fun v hv => by
    obtain ⟨k, hk⟩ := α.surjective ⟨v, hv⟩
    have hk : κ k = v := congrArg Subtype.val hk
    have h1 := hfk k
    rw [hk, coneOff_of_norm_eq_one hv.2] at h1
    have h2 := htop k
    rw [hk, ← h1] at h2
    rw [h2]
    constructor
    · intro h; exact ⟨_, ⟨(mf hv).1, h⟩, rfl⟩
    · rintro ⟨Q, ⟨h3, h4⟩, h5⟩
      rw [hπi h3 (mf hv).1 h5] at h4; exact h4
  have hn' : ∀ v ∈ layer, (coneOff f v).1 = 0 ↔ v.1 = 0 := fun v hv => by
    by_cases h : v = 0
    · subst h; simp [coneOff]
    · have h3 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 h
      have h4 := hn _ (unit_mem hv h)
      have e1 : (coneOff f v).1 = ‖v‖ * (f (‖v‖⁻¹ • v)).1 := rfl
      have e2 : (‖v‖⁻¹ • v).1 = ‖v‖⁻¹ * v.1 := rfl
      rw [e1, mul_eq_zero, or_iff_right h3, h4, e2, mul_eq_zero, or_iff_right (inv_ne_zero h3)]
  refine ⟨fun k => π (coneOff f (κ k)), (hπ.comp (continuousOn_coneOff mf cf) fun Q hQ => (coneOff_mem mf hQ).1).comp_continuous hκ hKm, ?_, ?_, hfk, fun k => ?_⟩
  · intro k k' h
    have h1 := hπi (coneOff_mem mf (hKm k)).1 (coneOff_mem mf (hKm k')).1 h
    have h2 := congrArg (coneOff f') h1
    rw [coneOff_comp mf i1 (hKm k), coneOff_comp mf i1 (hKm k')] at h2
    exact hκi h2
  · ext w
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨_, (coneOff_mem mf (hKm k)).1, rfl⟩
    · rintro ⟨Q, hQ, rfl⟩
      obtain ⟨k, hk⟩ : coneOff f' Q ∈ range κ := by rw [hκr]; exact (coneOff_mem mf' hQ).1
      exact ⟨k, by show π (coneOff f (κ k)) = _; rw [hk, coneOff_comp mf' i2 hQ]⟩
  · rw [← hn' _ (hKm k)]
    constructor
    · intro h; exact ⟨_, ⟨(coneOff_mem mf (hKm k)).1, h⟩, rfl⟩
    · rintro ⟨Q, ⟨h3, h4⟩, h5⟩
      rw [hπi h3 (coneOff_mem mf (hKm k)).1 h5] at h4; exact h4

end Layer

section Extend

open GX.SingularChartStructure GX.SurgeryKey GX.AnnulusIso GX.SphHemiCone GX.EndsProjective GX.SurgeryExample GX.ParticleChart GX.SurgerySlice
open GX.AnnulusNormalForm (leafSign)

universe v

variable {S : Type v} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {x : Susp S} {θ : ℝ} [hθ0 : Fact (0 < θ)] {t₀ δ δ' : ℝ} {Φ : offFutures B x → ParticleSpace θ} {ρ₀ ρ₁ : S → ℝ≥0} {E : Susp S → ParticleSpace θ}

/-- The scale at the level `u` of the layer. -/
def layerScale (δ δ' u : ℝ) : ℝ := (Real.tan δ + (1 - u) * (Real.tan δ' - Real.tan δ)) / Real.tan δ'

/-- The layer `{σ ≤ ±(t − t₀), δ ≤ ±(t − t₀) ≤ δ'}` as a cylinder. -/
def layerParam (θ t₀ δ δ' : ℝ) [Fact (0 < θ)] (b : Bool) (P : ℝ × ℂ) : ParticleSpace θ := coneParam θ t₀ δ' b (layerScale δ δ' P.1, layerScale δ δ' P.1 • P.2)

theorem layerScale_facts (h0 : 0 < δ) (h1 : δ < δ') (h2 : δ' < Real.pi / 2) (u : ℝ) : (layerScale δ δ' u ≤ 1 ↔ 0 ≤ u) ∧ (layerScale δ δ' u = 1 ↔ u = 0) ∧ (Real.tan δ ≤ layerScale δ δ' u * Real.tan δ' ↔ u ≤ 1) ∧ (layerScale δ δ' u * Real.tan δ' = Real.tan δ ↔ u = 1) ∧ (u ≤ 1 → 0 < layerScale δ δ' u) := by
  have a0 : 0 < Real.tan δ := Real.tan_pos_of_pos_of_lt_pi_div_two h0 (h1.trans h2)
  have a1 : Real.tan δ < Real.tan δ' := Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two h0.le h2 h1
  have a2 : 0 < Real.tan δ' := a0.trans a1
  have a3 : 0 < Real.tan δ' - Real.tan δ := sub_pos.2 a1
  have e : layerScale δ δ' u * Real.tan δ' = Real.tan δ + (1 - u) * (Real.tan δ' - Real.tan δ) := div_mul_cancel₀ _ a2.ne'
  refine ⟨?_, ?_, ?_, ?_, fun hu => ?_⟩
  · rw [layerScale, div_le_one a2]; constructor <;> intro h <;> nlinarith
  · rw [layerScale, div_eq_one_iff_eq a2.ne']
    constructor
    · intro h
      have : u * (Real.tan δ' - Real.tan δ) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right a3.ne'
    · rintro rfl; ring
  · rw [e]; constructor <;> intro h <;> nlinarith
  · rw [e]
    constructor
    · intro h
      have : (1 - u) * (Real.tan δ' - Real.tan δ) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_right a3.ne']
    · rintro rfl; ring
  · refine div_pos ?_ a2; nlinarith

theorem continuous_layerParam (b : Bool) : Continuous (layerParam θ t₀ δ δ' b) := by
  have h : Continuous (layerScale δ δ') := by unfold layerScale; fun_prop
  exact (continuous_coneParam b).comp ((h.comp continuous_fst).prodMk ((h.comp continuous_fst).smul continuous_snd))

/-- The values on the layer, its bottom, side, and top. -/
theorem layerParam_iff (h0 : 0 < δ) (h1 : δ < δ') (h2 : δ' < Real.pi / 2) (b : Bool) {P : ℝ × ℂ} (hP : P.1 ≤ 1) :
    (rad (layerParam θ t₀ δ δ' b P).2 ≤ leafSign b * ((layerParam θ t₀ δ δ' b P).1 - t₀) ↔ ‖P.2‖ ≤ 1) ∧ (rad (layerParam θ t₀ δ δ' b P).2 = leafSign b * ((layerParam θ t₀ δ δ' b P).1 - t₀) ↔ ‖P.2‖ = 1) ∧
      (leafSign b * ((layerParam θ t₀ δ δ' b P).1 - t₀) ≤ δ' ↔ 0 ≤ P.1) ∧ (leafSign b * ((layerParam θ t₀ δ δ' b P).1 - t₀) = δ' ↔ P.1 = 0) ∧ δ ≤ leafSign b * ((layerParam θ t₀ δ δ' b P).1 - t₀) ∧ (leafSign b * ((layerParam θ t₀ δ δ' b P).1 - t₀) = δ ↔ P.1 = 1) := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := layerScale_facts h0 h1 h2 P.1
  have hs := s5 hP
  obtain ⟨c1, c2, c3, c4, -⟩ := coneParam_iff (θ := θ) (t₀ := t₀) (h0.trans h1) h2 b (layerScale δ δ' P.1, layerScale δ δ' P.1 • P.2)
  have hd : δ = Real.arctan (Real.tan δ) := (Real.arctan_tan (by linarith) (h1.trans h2)).symm
  have ht := coneParam_time (θ := θ) (t₀ := t₀) (δ := δ') b (layerScale δ δ' P.1, layerScale δ δ' P.1 • P.2)
  have hn : ‖layerScale δ δ' P.1 • P.2‖ = layerScale δ δ' P.1 * ‖P.2‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
  refine ⟨c1.trans ?_, c2.trans ?_, c3.trans s1, c4.trans s2, ?_, ?_⟩
  · show ‖layerScale δ δ' P.1 • P.2‖ ≤ layerScale δ δ' P.1 ↔ _
    rw [hn, mul_le_iff_le_one_right hs]
  · show ‖layerScale δ δ' P.1 • P.2‖ = layerScale δ δ' P.1 ↔ _
    rw [hn, mul_eq_left₀ hs.ne']
  · unfold layerParam; rw [ht, hd]
    conv_rhs => rw [← hd]
    exact Real.arctan_strictMono.monotone (s3.2 hP)
  · unfold layerParam; rw [ht]
    conv_lhs => rhs; rw [hd]
    rw [Real.arctan_injective.eq_iff]; exact s4

theorem layerParam_injOn (h0 : 0 < δ) (h1 : δ < δ') (h2 : δ' < Real.pi / 2) (b : Bool) : InjOn (layerParam θ t₀ δ δ' b) layer := fun P hP Q hQ e => by
  have a2 : 0 < Real.tan δ' := Real.tan_pos_of_pos_of_lt_pi_div_two (h0.trans h1) h2
  have a1 : Real.tan δ < Real.tan δ' := Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two h0.le h2 h1
  have e1 := coneParam_injective a2 b e
  have e2 : layerScale δ δ' P.1 = layerScale δ δ' Q.1 := congrArg Prod.fst e1
  have e3 : layerScale δ δ' P.1 • P.2 = layerScale δ δ' Q.1 • Q.2 := congrArg Prod.snd e1
  have e4 : P.1 = Q.1 := by
    have h3 := (div_left_inj' a2.ne').1 e2
    have h4 := mul_right_cancel₀ (sub_pos.2 a1).ne' (add_left_cancel h3)
    linarith
  have hs := (layerScale_facts h0 h1 h2 P.1).2.2.2.2 hP.2.1
  rw [← e2] at e3
  exact Prod.ext e4 (smul_right_injective ℂ hs.ne' e3)

theorem exists_layerParam (h0 : 0 < δ) (h1 : δ < δ') (h2 : δ' < Real.pi / 2) (b : Bool) {w : ParticleSpace θ} (w1 : rad w.2 ≤ leafSign b * (w.1 - t₀)) (w2 : δ ≤ leafSign b * (w.1 - t₀)) (w3 : leafSign b * (w.1 - t₀) ≤ δ') : ∃ P ∈ layer, layerParam θ t₀ δ δ' b P = w := by
  have a1 : Real.tan δ < Real.tan δ' := Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two h0.le h2 h1
  have a0 : 0 < Real.tan δ := Real.tan_pos_of_pos_of_lt_pi_div_two h0 (h1.trans h2)
  have a2 : 0 < Real.tan δ' := a0.trans a1
  obtain ⟨Q, rfl⟩ := exists_coneParam (θ := θ) (t₀ := t₀) (h0.trans h1) h2 b (h0.le.trans w2) w3
  have hs : Real.tan δ ≤ Q.1 * Real.tan δ' := by
    rw [coneParam_time] at w2
    rw [← Real.arctan_tan (x := δ) (by linarith) (h1.trans h2)] at w2
    exact Real.arctan_strictMono.le_iff_le.1 w2
  have hQ : 0 < Q.1 := by by_contra k; nlinarith
  set u : ℝ := 1 - (Q.1 * Real.tan δ' - Real.tan δ) / (Real.tan δ' - Real.tan δ) with hu
  have hu1 : u ≤ 1 := by rw [hu]; linarith [div_nonneg (sub_nonneg.2 hs) (sub_pos.2 a1).le]
  have hsu : layerScale δ δ' u = Q.1 := by
    rw [layerScale, hu, sub_sub_cancel, div_mul_cancel₀ _ (sub_pos.2 a1).ne', add_sub_cancel, mul_div_cancel_right₀ _ a2.ne']
  have e : layerParam θ t₀ δ δ' b (u, Q.1⁻¹ • Q.2) = coneParam θ t₀ δ' b Q := by
    show coneParam θ t₀ δ' b (layerScale δ δ' u, layerScale δ δ' u • Q.1⁻¹ • Q.2) = _
    rw [hsu, smul_smul, mul_inv_cancel₀ hQ.ne', one_smul]
  obtain ⟨c1, -, c3, -⟩ := layerParam_iff (θ := θ) (t₀ := t₀) h0 h1 h2 b (P := (u, Q.1⁻¹ • Q.2)) hu1
  rw [e] at c1 c3
  exact ⟨_, ⟨c3.1 w3, hu1, c1.1 w1⟩, e⟩

theorem layerParam_image (h0 : 0 < δ) (h1 : δ < δ') (h2 : δ' < Real.pi / 2) (b : Bool) :
    layerParam θ t₀ δ δ' b '' layer = {w | rad w.2 ≤ leafSign b * (w.1 - t₀) ∧ δ ≤ leafSign b * (w.1 - t₀) ∧ leafSign b * (w.1 - t₀) ≤ δ'} ∧
      layerParam θ t₀ δ δ' b '' {Q | Q ∈ layer ∧ ‖Q‖ = 1} = {w | (rad w.2 ≤ leafSign b * (w.1 - t₀) ∧ δ ≤ leafSign b * (w.1 - t₀) ∧ leafSign b * (w.1 - t₀) ≤ δ') ∧ (leafSign b * (w.1 - t₀) = δ ∨ rad w.2 = leafSign b * (w.1 - t₀))} ∧
      layerParam θ t₀ δ δ' b '' {Q | Q ∈ layer ∧ Q.1 = 0} = {w | (rad w.2 ≤ leafSign b * (w.1 - t₀) ∧ δ ≤ leafSign b * (w.1 - t₀) ∧ leafSign b * (w.1 - t₀) ≤ δ') ∧ leafSign b * (w.1 - t₀) = δ'} := by
  have hn : ∀ {P : ℝ × ℂ}, P ∈ layer → (‖P‖ = 1 ↔ P.1 = 1 ∨ ‖P.2‖ = 1) := fun {P} hP => by
    rw [Prod.norm_def, Real.norm_of_nonneg hP.1]
    constructor
    · intro h; rcases max_choice P.1 ‖P.2‖ with k | k <;> rw [k] at h
      exacts [Or.inl h, Or.inr h]
    · rintro (h | h) <;> rw [h]
      exacts [max_eq_left hP.2.2, max_eq_right hP.2.1]
  have key : ∀ {P : ℝ × ℂ}, P ∈ layer → layerParam θ t₀ δ δ' b P ∈ {w : ParticleSpace θ | rad w.2 ≤ leafSign b * (w.1 - t₀) ∧ δ ≤ leafSign b * (w.1 - t₀) ∧ leafSign b * (w.1 - t₀) ≤ δ'} := fun {P} hP => by
    obtain ⟨c1, -, c3, -, c5, -⟩ := layerParam_iff (θ := θ) (t₀ := t₀) h0 h1 h2 b hP.2.1
    exact ⟨c1.2 hP.2.2, c5, c3.2 hP.1⟩
  refine ⟨?_, ?_, ?_⟩ <;> ext w <;> constructor
  · rintro ⟨P, hP, rfl⟩; exact key hP
  · rintro ⟨w1, w2, w3⟩; obtain ⟨P, hP, rfl⟩ := exists_layerParam h0 h1 h2 b w1 w2 w3; exact ⟨P, hP, rfl⟩
  · rintro ⟨P, ⟨hP, hP1⟩, rfl⟩
    obtain ⟨-, c2, -, -, -, c6⟩ := layerParam_iff (θ := θ) (t₀ := t₀) h0 h1 h2 b hP.2.1
    exact ⟨key hP, ((hn hP).1 hP1).imp c6.2 c2.2⟩
  · rintro ⟨⟨w1, w2, w3⟩, w4⟩; obtain ⟨P, hP, rfl⟩ := exists_layerParam h0 h1 h2 b w1 w2 w3
    obtain ⟨-, c2, -, -, -, c6⟩ := layerParam_iff (θ := θ) (t₀ := t₀) h0 h1 h2 b hP.2.1
    exact ⟨P, ⟨hP, (hn hP).2 (w4.imp c6.1 c2.1)⟩, rfl⟩
  · rintro ⟨P, ⟨hP, hP1⟩, rfl⟩
    obtain ⟨-, -, -, c4, -⟩ := layerParam_iff (θ := θ) (t₀ := t₀) h0 h1 h2 b hP.2.1
    exact ⟨key hP, c4.2 hP1⟩
  · rintro ⟨⟨w1, w2, w3⟩, w4⟩; obtain ⟨P, hP, rfl⟩ := exists_layerParam h0 h1 h2 b w1 w2 w3
    obtain ⟨-, -, -, c4, -⟩ := layerParam_iff (θ := θ) (t₀ := t₀) h0 h1 h2 b hP.2.1
    exact ⟨P, ⟨hP, c4.1 w4⟩, rfl⟩

/-- The part of the closed cone of sign `b` between two heights. -/
def coneBetween (B : LiftedSingularHSStructure S) (ρ₀ ρ₁ : S → ℝ≥0) (b : Bool) : Set (Susp S) := {z | z ∈ B.causHull b ∧ ρ₀ z.dir ≤ z.r ∧ z.r ≤ ρ₁ z.dir}

omit hθ0 in
/-- It is a cylinder. -/
theorem exists_cylinder (hS : IsKeySphere B.toSingular θ) (hρ : Continuous ρ₀) (hρ' : Continuous ρ₁) (h0 : ∀ q, 0 < ρ₀ q) (h01 : ∀ q, ρ₀ q < ρ₁ q) (b : Bool) :
    CompactSpace (coneBetween B ρ₀ ρ₁ b) ∧ ∃ κ : coneBetween B ρ₀ ρ₁ b → ℝ × ℂ, Continuous κ ∧ Function.Injective κ ∧ range κ = layer ∧
      (∀ z, ‖(κ z).2‖ = 1 ↔ (z : Susp S).dir ∈ frontier (B.toSingular.hypPart b)) ∧ (∀ z, (κ z).1 = 1 ↔ (z : Susp S).r = ρ₀ (z : Susp S).dir) ∧ ∀ z, (κ z).1 = 0 ↔ (z : Susp S).r = ρ₁ (z : Susp S).dir := by
  have hA := hS.regular
  haveI : CompactSpace S := hA.sphere.some.symm.compactSpace
  haveI : T2Space S := hA.surface.1.t2Space
  set H := closure (B.toSingular.hypPart b) with hH
  obtain ⟨⟨ψ⟩, h1⟩ := GX.CollaredDisc.closure_hypPart hS b
  obtain ⟨h, -, h2⟩ := h1 ψ
  obtain ⟨m, hm⟩ : ∃ m : ℝ≥0, ∀ q, ρ₁ q ≤ m := by
    obtain ⟨m, hm⟩ := (isCompact_range hρ').bddAbove
    exact ⟨m, fun q => hm (mem_range_self q)⟩
  have hfac : ∀ z ∈ coneBetween B ρ₀ ρ₁ b, 0 < z.r ∧ z.dir ∈ H := fun z hz => by
    have hr := (h0 _).trans_le hz.2.1
    have := (LiftedSingularHSStructure.mem_suspCone_iff.1 (hz.1.resolve_left (Susp.notMem_O_iff.2 hr))).2
    rw [causPart_eq_closure hA] at this; exact ⟨hr, this⟩
  have hmk : ∀ {q r}, q ∈ H → ρ₀ q ≤ r → r ≤ ρ₁ q → Susp.mk (q, r) ∈ coneBetween B ρ₀ ρ₁ b := fun {q r} a c d => by
    have hr := (h0 q).trans_le c
    refine ⟨Or.inr (LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨hr, ?_⟩), ?_⟩ <;> rw [Susp.dir_mk_of_pos hr]
    · rw [causPart_eq_closure hA]; exact a
    · exact ⟨c, d⟩
  have hcomp : IsCompact (coneBetween B ρ₀ ρ₁ b) := by
    have e : coneBetween B ρ₀ ρ₁ b = Susp.mk '' {p : S × ℝ≥0 | (p ∈ H ×ˢ Icc 0 m ∧ ρ₀ p.1 ≤ p.2) ∧ p.2 ≤ ρ₁ p.1} := by
      ext z
      constructor
      · intro hz; exact ⟨(z.dir, z.r), ⟨⟨⟨(hfac z hz).2, zero_le, hz.2.2.trans (hm _)⟩, hz.2.1⟩, hz.2.2⟩, Susp.mk_dir_r z⟩
      · rintro ⟨⟨q, r⟩, ⟨⟨⟨a, -⟩, c⟩, d⟩, rfl⟩; exact hmk a c d
    rw [e]
    exact (((isClosed_closure.isCompact.prod isCompact_Icc).inter_right (isClosed_le (hρ.comp continuous_fst) continuous_snd)).inter_right (isClosed_le continuous_snd (hρ'.comp continuous_fst))).image Susp.continuous_mk
  refine ⟨isCompact_iff_compactSpace.1 hcomp, ?_⟩
  have hd : ∀ q, 0 < (ρ₁ q : ℝ) - ρ₀ q := fun q => sub_pos.2 (NNReal.coe_lt_coe.2 (h01 q))
  let κ : coneBetween B ρ₀ ρ₁ b → ℝ × ℂ := fun z => (((ρ₁ (z : Susp S).dir : ℝ) - (z : Susp S).r) / (ρ₁ (z : Susp S).dir - ρ₀ (z : Susp S).dir), h ⟨(z : Susp S).dir, (hfac z z.2).2⟩)
  have hdc : Continuous fun z : coneBetween B ρ₀ ρ₁ b => (z : Susp S).dir := continuous_iff_continuousAt.2 fun z =>
    ContinuousAt.comp (f := Subtype.val) (Susp.continuousAt_dir (hfac z z.2).1) continuous_subtype_val.continuousAt
  have hκc : Continuous κ := by
    refine Continuous.prodMk (Continuous.div ?_ ?_ fun z => (hd _).ne') (continuous_subtype_val.comp (h.continuous.comp (hdc.subtype_mk _)))
    · exact (NNReal.continuous_coe.comp (hρ'.comp hdc)).sub (NNReal.continuous_coe.comp (Susp.continuous_r.comp continuous_subtype_val))
    · exact (NNReal.continuous_coe.comp (hρ'.comp hdc)).sub (NNReal.continuous_coe.comp (hρ.comp hdc))
  have hk1 : ∀ z, (κ z).1 = ((ρ₁ (z : Susp S).dir : ℝ) - (z : Susp S).r) / (ρ₁ (z : Susp S).dir - ρ₀ (z : Susp S).dir) := fun _ => rfl
  refine ⟨κ, hκc, fun z z' e => ?_, ?_, fun z => h2 _, fun z => ?_, fun z => ?_⟩
  · have e2 : (z : Susp S).dir = (z' : Susp S).dir := congrArg Subtype.val (h.injective (Subtype.ext (congrArg Prod.snd e)))
    have e1 : (κ z).1 = (κ z').1 := congrArg Prod.fst e
    rw [hk1, hk1, e2, div_left_inj' (hd _).ne'] at e1
    have e3 : (z : Susp S).r = (z' : Susp S).r := NNReal.coe_injective (by linarith)
    exact Subtype.ext (by rw [← Susp.mk_dir_r (z : Susp S), ← Susp.mk_dir_r (z' : Susp S), e2, e3])
  · ext P
    constructor
    · rintro ⟨z, rfl⟩
      have a := NNReal.coe_le_coe.2 z.2.2.1
      have c := NNReal.coe_le_coe.2 z.2.2.2
      exact ⟨div_nonneg (by linarith) (hd _).le, (div_le_one (hd _)).2 (by linarith), mem_closedBall_zero_iff.1 (h _).2⟩
    · rintro ⟨p0, p1, p2⟩
      set q := h.symm ⟨P.2, mem_closedBall_zero_iff.2 p2⟩ with hq
      have hr0 : (ρ₀ (q : S) : ℝ) ≤ ρ₁ q - P.1 * (ρ₁ q - ρ₀ q) := by nlinarith [hd (q : S)]
      obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, (r : ℝ) = ρ₁ (q : S) - P.1 * (ρ₁ q - ρ₀ q) := ⟨⟨_, (NNReal.coe_nonneg _).trans hr0⟩, rfl⟩
      have a : ρ₀ (q : S) ≤ r := NNReal.coe_le_coe.1 (by rw [hr]; exact hr0)
      have c : r ≤ ρ₁ (q : S) := NNReal.coe_le_coe.1 (by rw [hr]; nlinarith [hd (q : S)])
      have hpos := (h0 (q : S)).trans_le a
      have hz := hmk q.2 a c
      have edir : (Susp.mk ((q : S), r)).dir = q := Susp.dir_mk_of_pos hpos
      refine ⟨⟨_, hz⟩, Prod.ext ?_ ?_⟩
      · rw [hk1]
        show ((ρ₁ (Susp.mk ((q : S), r)).dir : ℝ) - r) / (ρ₁ (Susp.mk ((q : S), r)).dir - ρ₀ (Susp.mk ((q : S), r)).dir) = _
        rw [edir, hr, sub_sub_cancel, mul_div_cancel_right₀ _ (hd _).ne']
      · show ((h ⟨(Susp.mk ((q : S), r)).dir, _⟩ : closedBall (0 : ℂ) 1) : ℂ) = P.2
        have : (⟨(Susp.mk ((q : S), r)).dir, (hfac _ hz).2⟩ : H) = q := Subtype.ext edir
        rw [this, hq, h.apply_symm_apply]
  · rw [hk1, div_eq_one_iff_eq (hd _).ne', sub_right_inj, NNReal.coe_inj]
  · rw [hk1, div_eq_zero_iff, or_iff_left (hd _).ne', sub_eq_zero, NNReal.coe_inj, eq_comm]

/-- `leafSign b * (t − t₀)` for two signs. -/
theorem leafSign_mul_ne {b b' : Bool} (h : b' ≠ b) (u : ℝ) : leafSign b' * u = -(leafSign b * u) := by cases b <;> cases b' <;> simp_all [leafSign]

/-- **One half of the extension**, between the heights `ρ₀` and `ρ₁`. -/
theorem IsConeChange.exists_between (hE : IsConeChange B x t₀ Φ δ ρ₀ E) (st : IsStar B x t₀ Φ δ ρ₀) (st' : IsStar B x t₀ Φ δ' ρ₁) (hB : IsLiftedSingularHSSurface S B) (hS : IsKeySphere B.toSingular θ) (hx : x ∈ (Susp.O : Set (Susp S))) (key : IsKeyEmbedding B x t₀ Φ)
    (h0 : 0 < δ) (h1 : δ < δ') (h2 : δ' < Real.pi / 2) (h01 : ∀ q, ρ₀ q < ρ₁ q) (b : Bool) :
    IsCompact (coneBetween B ρ₀ ρ₁ b) ∧ ∃ G : coneBetween B ρ₀ ρ₁ b → ParticleSpace θ, Continuous G ∧ Function.Injective G ∧ range G = {w | rad w.2 ≤ leafSign b * (w.1 - t₀) ∧ δ ≤ leafSign b * (w.1 - t₀) ∧ leafSign b * (w.1 - t₀) ≤ δ'} ∧
      (∀ z : coneBetween B ρ₀ ρ₁ b, (z : Susp S).r = ρ₀ (z : Susp S).dir → G z = E z) ∧ (∀ (z : coneBetween B ρ₀ ρ₁ b) (hz : (z : Susp S) ∈ offFutures B x), G z = Φ ⟨z, hz⟩) ∧
      (∀ z : coneBetween B ρ₀ ρ₁ b, leafSign b * ((G z).1 - t₀) = δ' ↔ (z : Susp S).r = ρ₁ (z : Susp S).dir) ∧ ∀ z : coneBetween B ρ₀ ρ₁ b, rad (G z).2 = leafSign b * ((G z).1 - t₀) → (z : Susp S) ∈ offFutures B x := by
  have hA := hS.regular
  obtain ⟨hK, κ, k1, k2, k3, k4, k5, k6⟩ := exists_cylinder hS st.cont st'.cont st.pos h01 b
  obtain ⟨i1, i2, i3⟩ := layerParam_image (θ := θ) (t₀ := t₀) h0 h1 h2 b
  obtain ⟨E₁, hE₁⟩ := st'.exists_isConeChange hB hS hx key (h0.trans h1) h2
  have hKm : ∀ z, κ z ∈ layer := fun z => k3 ▸ mem_range_self z
  have hpos : ∀ z : coneBetween B ρ₀ ρ₁ b, 0 < (z : Susp S).r := fun z => (st.pos _).trans_le z.2.2.1
  have hcl : ∀ z : coneBetween B ρ₀ ρ₁ b, (z : Susp S) ∈ closedCones B := fun z => (closedCones_iff hB hx).2 ⟨b, z.2.1⟩
  have hoff : ∀ z : coneBetween B ρ₀ ρ₁ b, ‖(κ z).2‖ = 1 ↔ (z : Susp S) ∈ offFutures B x := fun z => by
    rw [k4, mem_offFutures_iff hB hA hx z.2.1, or_iff_right]
    intro k; have := hpos z; rw [k, show x.r = 0 from hx] at this; exact lt_irrefl _ this
  have hn : ∀ z, ‖κ z‖ = 1 ↔ (z : Susp S).r = ρ₀ (z : Susp S).dir ∨ (z : Susp S) ∈ offFutures B x := fun z => by
    rw [← hoff, ← k5, Prod.norm_def, Real.norm_of_nonneg (hKm z).1]
    constructor
    · intro h; rcases max_choice (κ z).1 ‖(κ z).2‖ with k | k <;> rw [k] at h
      exacts [Or.inl h, Or.inr h]
    · rintro (h | h) <;> rw [h]
      exacts [max_eq_left (hKm z).2.2, max_eq_right (hKm z).2.1]
  classical
  let F : Susp S → ParticleSpace θ := fun z => if h : z ∈ offFutures B x then Φ ⟨z, h⟩ else E z
  have F1 : ∀ z (h : z ∈ offFutures B x), F z = Φ ⟨z, h⟩ := fun z h => dif_pos h
  have F2 : ∀ z : coneBetween B ρ₀ ρ₁ b, (z : Susp S).r = ρ₀ (z : Susp S).dir → F z = E z := fun z h => by
    by_cases k : (z : Susp S) ∈ offFutures B x
    · rw [F1 _ k, hE.ext ⟨z, k⟩ (hcl z) h.le]
    · exact dif_neg k
  have hoffm : ∀ (z : coneBetween B ρ₀ ρ₁ b) (h : (z : Susp S) ∈ offFutures B x), rad (F z).2 = leafSign b * ((F z).1 - t₀) ∧ δ ≤ leafSign b * ((F z).1 - t₀) ∧ leafSign b * ((F z).1 - t₀) ≤ δ' ∧ (leafSign b * ((F z).1 - t₀) = δ' ↔ (z : Susp S).r = ρ₁ (z : Susp S).dir) := fun z h => by
    rw [F1 _ h]
    have e1 := st'.side ⟨z, h⟩ b z.2.1
    obtain ⟨e2, e3⟩ := st'.height_le hB hA hx key (h0.trans h1) (b := b) ⟨z, h⟩ ⟨z.2.1, z.2.2.2⟩
    refine ⟨e1, ?_, e2, e3⟩
    have e4 : ¬ |(Φ ⟨z, h⟩).1 - t₀| < δ := fun k => not_lt.2 z.2.2.1 ((st.lt_iff ⟨z, h⟩ (hcl z)).1 k)
    rw [← ConeSlice.abs_leafSign_mul b, abs_of_nonneg (e1 ▸ rad_nonneg _)] at e4
    exact not_lt.1 e4
  have hbot : ∀ (z : coneBetween B ρ₀ ρ₁ b), (z : Susp S).r = ρ₀ (z : Susp S).dir → rad (F z).2 ≤ leafSign b * ((F z).1 - t₀) ∧ leafSign b * ((F z).1 - t₀) = δ := fun z h => by
    rw [F2 z h]
    have e1 : E z ∈ {w : ParticleSpace θ | rad w.2 ≤ leafSign b * (w.1 - t₀) ∧ leafSign b * (w.1 - t₀) ≤ δ} := hE.image b ▸ ⟨z, ⟨z.2.1, h.le⟩, rfl⟩
    exact ⟨e1.1, (hE.top b z ⟨z.2.1, h.le⟩).2 h⟩
  let FL : {k : coneBetween B ρ₀ ρ₁ b // ‖κ k‖ = 1} → ParticleSpace θ := fun k => F (k : coneBetween B ρ₀ ρ₁ b)
  have hFc : Continuous FL := by
    let Z1 : Set {k : coneBetween B ρ₀ ρ₁ b // ‖κ k‖ = 1} := {k | ‖(κ k).2‖ = 1}
    let Z2 : Set {k : coneBetween B ρ₀ ρ₁ b // ‖κ k‖ = 1} := {k | (κ k).1 = 1}
    have c1 : IsClosed Z1 := isClosed_eq (by fun_prop) continuous_const
    have c2 : IsClosed Z2 := isClosed_eq (by fun_prop) continuous_const
    have cu : Z1 ∪ Z2 = univ := eq_univ_of_forall fun k => ((hn k).1 k.2).elim (fun h => Or.inr ((k5 k).2 h)) fun h => Or.inl ((hoff k).2 h)
    rw [← continuousOn_univ, ← cu]
    have cv : Continuous fun k : {k : coneBetween B ρ₀ ρ₁ b // ‖κ k‖ = 1} => ((k : coneBetween B ρ₀ ρ₁ b) : Susp S) := continuous_subtype_val.comp continuous_subtype_val
    refine ContinuousOn.union_of_isClosed ?_ ?_ c1 c2
    · rw [continuousOn_iff_continuous_restrict]
      have : Continuous fun k : Z1 => Φ ⟨((k : {k : coneBetween B ρ₀ ρ₁ b // ‖κ k‖ = 1}) : coneBetween B ρ₀ ρ₁ b), (hoff _).1 k.2⟩ := key.emb.embedding.continuous.comp (Continuous.subtype_mk (cv.comp continuous_subtype_val) _)
      convert this using 1
      funext k; exact F1 _ _
    · refine (hE.cont.comp cv.continuousOn fun k hk => ⟨hcl k, ((k5 k).1 hk).le⟩).congr fun k hk => F2 k ((k5 k).1 hk)
  have hopen : ∀ (z : coneBetween B ρ₀ ρ₁ b), (z : Susp S).r = ρ₀ (z : Susp S).dir → (z : Susp S) ∉ offFutures B x → F z ∈ particleCones θ t₀ := fun z h h' => by
    rw [F2 z h]; exact (hE.off z (hcl z) h.le).2 h'
  have hΦo : ∀ z : offFutures B x, Φ z ∉ particleCones θ t₀ := fun z h => by
    have : Φ z ∈ (particleCones θ t₀)ᶜ := key.range ▸ mem_range_self z
    exact this h
  have hFi : Function.Injective FL := fun k k' e => by
    have e : F (k : coneBetween B ρ₀ ρ₁ b) = F (k' : coneBetween B ρ₀ ρ₁ b) := e
    refine Subtype.ext (Subtype.ext ?_)
    by_cases h : ((k : coneBetween B ρ₀ ρ₁ b) : Susp S) ∈ offFutures B x <;> by_cases h' : ((k' : coneBetween B ρ₀ ρ₁ b) : Susp S) ∈ offFutures B x
    · rw [F1 _ h, F1 _ h'] at e; exact congrArg (Subtype.val : offFutures B x → Susp S) (key.emb.embedding.injective e)
    · have := hopen k' (((hn k').1 k'.2).resolve_right h') h'
      rw [← e, F1 _ h] at this; exact absurd this (hΦo _)
    · have := hopen k (((hn k).1 k.2).resolve_right h) h
      rw [e, F1 _ h'] at this; exact absurd this (hΦo _)
    · have a := ((hn k).1 k.2).resolve_right h
      have a' := ((hn k').1 k'.2).resolve_right h'
      rw [F2 k a, F2 k' a'] at e
      exact hE.inj ⟨hcl k, a.le⟩ ⟨hcl k', a'.le⟩ e
  have hFr : range FL = layerParam θ t₀ δ δ' b '' {Q | Q ∈ layer ∧ ‖Q‖ = 1} := by
    rw [i2]
    ext w
    constructor
    · rintro ⟨k, rfl⟩
      show F (k : coneBetween B ρ₀ ρ₁ b) ∈ _
      rcases (hn k).1 k.2 with h | h
      · obtain ⟨e1, e2⟩ := hbot k h
        exact ⟨⟨e1, e2.ge, by rw [e2]; exact h1.le⟩, Or.inl e2⟩
      · obtain ⟨e1, e2, e3, -⟩ := hoffm k h
        exact ⟨⟨e1.le, e2, e3⟩, Or.inr e1⟩
    · rintro ⟨⟨w1, w2, w3⟩, w4⟩
      rcases w4 with w4 | w4
      · obtain ⟨z, hz, rfl⟩ : w ∈ E '' coneBelow B ρ₀ b := by rw [hE.image]; exact ⟨w1, w4.le⟩
        have h := (hE.top b z hz).1 w4
        let k : coneBetween B ρ₀ ρ₁ b := ⟨z, hz.1, h.ge, h.le.trans (h01 _).le⟩
        exact ⟨⟨k, (hn k).2 (Or.inl h)⟩, F2 k h⟩
      · obtain ⟨z, hz, rfl⟩ : w ∈ E₁ '' coneBelow B ρ₁ b := by rw [hE₁.image]; exact ⟨w1, w3⟩
        have hzc : z ∈ closedCones B := (closedCones_iff hB hx).2 ⟨b, hz.1⟩
        have e1 : |(E₁ z).1 - t₀| = leafSign b * ((E₁ z).1 - t₀) := by rw [← ConeSlice.abs_leafSign_mul b, abs_of_nonneg (h0.le.trans w2)]
        have h : z ∈ offFutures B x := by
          by_contra k
          have k := (hE₁.off z hzc hz.2).2 k
          have k : rad (E₁ z).2 < |(E₁ z).1 - t₀| := k
          rw [e1, w4] at k; exact lt_irrefl _ k
        have e2 := hE₁.ext ⟨z, h⟩ hzc hz.2
        have h3 : ρ₀ z.dir ≤ z.r := not_lt.1 fun k => by
          have := (st.lt_iff ⟨z, h⟩ hzc).2 k
          rw [← e2, e1] at this; linarith
        let k : coneBetween B ρ₀ ρ₁ b := ⟨z, hz.1, h3, hz.2⟩
        exact ⟨⟨k, (hn k).2 (Or.inr h)⟩, (F1 z h).trans e2.symm⟩
  have hFt : ∀ k : {k : coneBetween B ρ₀ ρ₁ b // ‖κ k‖ = 1}, (κ k).1 = 0 ↔ FL k ∈ layerParam θ t₀ δ δ' b '' {Q | Q ∈ layer ∧ Q.1 = 0} := fun k => by
    have hm : FL k ∈ layerParam θ t₀ δ δ' b '' {Q | Q ∈ layer ∧ ‖Q‖ = 1} := hFr ▸ mem_range_self k
    rw [i2] at hm
    rw [i3, k6]
    refine Iff.trans ?_ (and_iff_right hm.1).symm
    show _ ↔ leafSign b * ((F (k : coneBetween B ρ₀ ρ₁ b)).1 - t₀) = δ'
    by_cases h : ((k : coneBetween B ρ₀ ρ₁ b) : Susp S) ∈ offFutures B x
    · exact (hoffm k h).2.2.2.symm
    · have a := ((hn k).1 k.2).resolve_right h
      refine iff_of_false (fun e => (h01 _).ne (a.symm.trans e)) fun e => ?_
      rw [(hbot k a).2] at e; exact h1.ne e
  obtain ⟨G, g1, g2, g3, g4, g5⟩ := exists_extension_layer k1 k2 k3 (continuous_layerParam (θ := θ) (t₀ := t₀) b).continuousOn (layerParam_injOn h0 h1 h2 b) hFc hFi hFr hFt
  have hGm : ∀ z, G z ∈ {w : ParticleSpace θ | rad w.2 ≤ leafSign b * (w.1 - t₀) ∧ δ ≤ leafSign b * (w.1 - t₀) ∧ leafSign b * (w.1 - t₀) ≤ δ'} := fun z => by rw [← i1, ← g3]; exact mem_range_self z
  refine ⟨isCompact_iff_compactSpace.2 hK, G, g1, g2, g3.trans i1, fun z hz => (g4 ⟨z, (hn z).2 (Or.inl hz)⟩).trans (F2 z hz), fun z hz => (g4 ⟨z, (hn z).2 (Or.inr hz)⟩).trans (F1 z hz), fun z => ?_, fun z hz => ?_⟩
  · rw [← k6, g5, i3]; exact ⟨fun h => ⟨hGm z, h⟩, fun h => h.2⟩
  · obtain ⟨k, hk⟩ : G z ∈ range FL := by rw [hFr, i2]; exact ⟨hGm z, Or.inr hz⟩
    have e : (k : coneBetween B ρ₀ ρ₁ b) = z := g2 ((g4 k).trans hk)
    rw [← e]
    by_contra h
    have h3 := hopen k (((hn k).1 k.2).resolve_right h) h
    have h4 : F (k : coneBetween B ρ₀ ρ₁ b) = G z := hk
    rw [h4] at h3
    have h3 : rad (G z).2 < |(G z).1 - t₀| := h3
    rw [← ConeSlice.abs_leafSign_mul b, ← hz, abs_of_nonneg (rad_nonneg _)] at h3
    exact lt_irrefl _ h3

/-- **A change of the cones extends to larger cones.** -/
theorem IsConeChange.exists_extend (hE : IsConeChange B x t₀ Φ δ ρ₀ E) (st : IsStar B x t₀ Φ δ ρ₀) (st' : IsStar B x t₀ Φ δ' ρ₁) (hB : IsLiftedSingularHSSurface S B) (hS : IsKeySphere B.toSingular θ) (hx : x ∈ (Susp.O : Set (Susp S))) (key : IsKeyEmbedding B x t₀ Φ)
    (h0 : 0 < δ) (h1 : δ < δ') (h2 : δ' < Real.pi / 2) (h01 : ∀ q, ρ₀ q < ρ₁ q) :
    ∃ E', IsConeChange B x t₀ Φ δ' ρ₁ E' ∧ ∀ z ∈ closedCones B, z.r ≤ ρ₀ z.dir → E' z = E z := by
  haveI : T2Space S := hS.regular.surface.1.t2Space
  choose hcomp G g1 g2 g3 g4 g5 g6 g7 using hE.exists_between st st' hB hS hx key h0 h1 h2 h01
  obtain ⟨E₁, hE₁⟩ := st'.exists_isConeChange hB hS hx key (h0.trans h1) h2
  set K₀ := {z : Susp S | z ∈ closedCones B ∧ z.r ≤ ρ₀ z.dir} with hK₀
  set K₁ := {z : Susp S | z ∈ closedCones B ∧ z.r ≤ ρ₁ z.dir} with hK₁
  have hGm : ∀ b z, rad (G b z).2 ≤ leafSign b * ((G b z).1 - t₀) ∧ δ ≤ leafSign b * ((G b z).1 - t₀) ∧ leafSign b * ((G b z).1 - t₀) ≤ δ' := fun b z => by
    have : G b z ∈ {w : ParticleSpace θ | rad w.2 ≤ leafSign b * (w.1 - t₀) ∧ δ ≤ leafSign b * (w.1 - t₀) ∧ leafSign b * (w.1 - t₀) ≤ δ'} := g3 b ▸ mem_range_self z
    exact this
  have hEm : ∀ b z, z ∈ coneBelow B ρ₀ b → rad (E z).2 ≤ leafSign b * ((E z).1 - t₀) ∧ leafSign b * ((E z).1 - t₀) ≤ δ := fun b z hz => by
    have : E z ∈ {w : ParticleSpace θ | rad w.2 ≤ leafSign b * (w.1 - t₀) ∧ leafSign b * (w.1 - t₀) ≤ δ} := hE.image b ▸ ⟨z, hz, rfl⟩
    exact this
  have hcl : ∀ {b z}, z ∈ B.causHull b → z ∈ closedCones B := fun {b z} h => (closedCones_iff hB hx).2 ⟨b, h⟩
  classical
  let E' : Susp S → ParticleSpace θ := fun z => if z.r ≤ ρ₀ z.dir then E z else if h : z ∈ coneBetween B ρ₀ ρ₁ true then G true ⟨z, h⟩ else if h : z ∈ coneBetween B ρ₀ ρ₁ false then G false ⟨z, h⟩ else (t₀, apex)
  have e0 : ∀ z, z.r ≤ ρ₀ z.dir → E' z = E z := fun z h => if_pos h
  have e1 : ∀ b z (h : z ∈ coneBetween B ρ₀ ρ₁ b), E' z = G b ⟨z, h⟩ := fun b z h => by
    by_cases k : z.r ≤ ρ₀ z.dir
    · rw [e0 z k, g4 b ⟨z, h⟩ (le_antisymm k h.2.1)]
    · have hzO : z ∉ (Susp.O : Set (Susp S)) := Susp.notMem_O_iff.2 ((st.pos _).trans_le h.2.1)
      cases b
      · have k' : z ∉ coneBetween B ρ₀ ρ₁ true := fun k' => hzO (mem_O_of_mem_causHull k'.1 h.1 (by decide))
        exact (if_neg k).trans ((dif_neg k').trans (dif_pos h))
      · exact (if_neg k).trans (dif_pos h)
  have hsplit : ∀ z ∈ K₁, z ∈ K₀ ∨ ∃ b, z ∈ coneBetween B ρ₀ ρ₁ b := fun z hz => by
    rcases le_total z.r (ρ₀ z.dir) with k | k
    · exact Or.inl ⟨hz.1, k⟩
    · obtain ⟨b, hb⟩ := (closedCones_iff hB hx).1 hz.1
      exact Or.inr ⟨b, hb, k, hz.2⟩
  have hun : K₁ = K₀ ∪ (coneBetween B ρ₀ ρ₁ true ∪ coneBetween B ρ₀ ρ₁ false) := by
    ext z
    constructor
    · intro hz
      rcases hsplit z hz with k | ⟨b, k⟩
      · exact Or.inl k
      · cases b
        exacts [Or.inr (Or.inr k), Or.inr (Or.inl k)]
    · rintro (k | k | k)
      exacts [⟨k.1, k.2.trans (h01 _).le⟩, ⟨hcl k.1, k.2.2⟩, ⟨hcl k.1, k.2.2⟩]
  have hGc : ∀ b, ContinuousOn E' (coneBetween B ρ₀ ρ₁ b) := fun b => by
    rw [continuousOn_iff_continuous_restrict]
    convert g1 b using 1; funext z; exact e1 b z z.2
  -- below and between
  have hmix : ∀ z ∈ K₀, ∀ b, ∀ (z' : Susp S) (h' : z' ∈ coneBetween B ρ₀ ρ₁ b), E z = G b ⟨z', h'⟩ → z = z' := fun z hz b z' h' e => by
    obtain ⟨b₁, hb₁⟩ := (closedCones_iff hB hx).1 hz.1
    obtain ⟨m1, m2⟩ := hEm b₁ z ⟨hb₁, hz.2⟩
    obtain ⟨n1, n2, n3⟩ := hGm b ⟨z', h'⟩
    rw [← e] at n1 n2 n3
    have hbb : b₁ = b := by
      by_contra k
      rw [leafSign_mul_ne k] at m1
      linarith [rad_nonneg (E z).2]
    subst hbb
    have k1 := (hE.top b₁ z ⟨hb₁, hz.2⟩).1 (le_antisymm m2 n2)
    have k2 : z ∈ coneBetween B ρ₀ ρ₁ b₁ := ⟨hb₁, k1.ge, hz.2.trans (h01 _).le⟩
    rw [← g4 b₁ ⟨z, k2⟩ k1] at e
    exact congrArg Subtype.val (g2 b₁ e)
  refine ⟨E', ⟨?_, ?_, hE₁.compact, fun b => ?_, fun z h h' => ?_, fun b z hz => ?_, fun z h h' => ?_⟩, fun z _ h => e0 z h⟩
  · show ContinuousOn E' K₁
    rw [hun]
    refine ContinuousOn.union_of_isClosed (hE.cont.congr fun z hz => e0 z hz.2) (ContinuousOn.union_of_isClosed (hGc true) (hGc false) (hcomp true).isClosed (hcomp false).isClosed) hE.compact.isClosed ((hcomp true).isClosed.union (hcomp false).isClosed)
  · intro z hz z' hz' e
    rcases hsplit z hz with k | ⟨b, k⟩ <;> rcases hsplit z' hz' with k' | ⟨b', k'⟩
    · rw [e0 z k.2, e0 z' k'.2] at e; exact hE.inj k k' e
    · rw [e0 z k.2, e1 b' z' k'] at e; exact hmix z k b' z' k' e
    · rw [e0 z' k'.2, e1 b z k] at e; exact (hmix z' k' b z k e.symm).symm
    · rw [e1 b z k, e1 b' z' k'] at e
      have hbb : b' = b := by
        by_contra hne
        obtain ⟨m1, m2, -⟩ := hGm b ⟨z, k⟩
        obtain ⟨n1, n2, -⟩ := hGm b' ⟨z', k'⟩
        rw [← e, leafSign_mul_ne hne] at n2
        linarith
      subst hbb
      exact congrArg Subtype.val (g2 b' e)
  · ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases le_total z.r (ρ₀ z.dir) with k | k
      · rw [e0 z k]; obtain ⟨m1, m2⟩ := hEm b z ⟨hz.1, k⟩; exact ⟨m1, m2.trans h1.le⟩
      · rw [e1 b z ⟨hz.1, k, hz.2⟩]; obtain ⟨m1, -, m3⟩ := hGm b ⟨z, hz.1, k, hz.2⟩; exact ⟨m1, m3⟩
    · rintro ⟨w1, w2⟩
      rcases le_total (leafSign b * (w.1 - t₀)) δ with k | k
      · obtain ⟨z, hz, rfl⟩ : w ∈ E '' coneBelow B ρ₀ b := by rw [hE.image]; exact ⟨w1, k⟩
        exact ⟨z, ⟨hz.1, hz.2.trans (h01 _).le⟩, e0 z hz.2⟩
      · obtain ⟨z, rfl⟩ : w ∈ range (G b) := by rw [g3]; exact ⟨w1, k, w2⟩
        exact ⟨z, ⟨z.2.1, z.2.2.2⟩, e1 b z z.2⟩
  · rcases hsplit z ⟨h, h'⟩ with k | ⟨b, k⟩
    · rw [e0 _ k.2, hE.ext z h k.2]
    · rw [e1 b _ k, g5 b ⟨z, k⟩ z.2]
  · rcases le_or_gt z.r (ρ₀ z.dir) with k | k
    · rw [e0 z k]
      exact iff_of_false (fun e => by linarith [(hEm b z ⟨hz.1, k⟩).2]) fun e => (k.trans_lt (h01 _)).ne e
    · rw [e1 b z ⟨hz.1, k.le, hz.2⟩]; exact g6 b _
  · rcases hsplit z ⟨h, h'⟩ with k | ⟨b, k⟩
    · rw [e0 _ k.2]; exact hE.off z h k.2
    · rw [e1 b _ k]
      obtain ⟨m1, m2, -⟩ := hGm b ⟨z, k⟩
      have e : |(G b ⟨z, k⟩).1 - t₀| = leafSign b * ((G b ⟨z, k⟩).1 - t₀) := by rw [← ConeSlice.abs_leafSign_mul b, abs_of_nonneg (h0.le.trans m2)]
      constructor
      · intro h3 h4
        rw [g5 b ⟨z, k⟩ h4] at h3
        have : Φ ⟨z, h4⟩ ∈ (particleCones θ t₀)ᶜ := key.range ▸ mem_range_self _
        exact this h3
      · intro h3
        show rad _ < |_|
        rw [e]; exact lt_of_le_of_ne m1 fun h4 => h3 (g7 b _ h4)

end Extend

/-! ## 10. The theorem -/

section Retraction

open GX.SliceHomotopy
open scoped ContinuousMap

/-- **A homotopy in `N` moves « the inclusion is a homotopy equivalence »** from the image of `P` to that of `Q`, for an embedding `j` of `N` in `X`. -/
theorem isHEquivInclusion_image {N X : Type*} [TopologicalSpace N] [TopologicalSpace X] {j : N → X} (hj : IsEmbedding j) {P Q : Set N} (hk : ∃ k : P ≃ₜ Q, (⟨Subtype.val, continuous_subtype_val⟩ : C(P, N)).Homotopic ⟨fun z => k z, continuous_subtype_val.comp k.continuous⟩)
    (h : IsHEquivInclusion (j '' P)) : IsHEquivInclusion (j '' Q) := by
  obtain ⟨k, hk⟩ := hk
  obtain ⟨h, hh⟩ := h
  let eP : P ≃ₜ j '' P := hj.homeomorphImage P
  let eQ : Q ≃ₜ j '' Q := hj.homeomorphImage Q
  let f : C((j '' Q : Set X), X) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : (j '' Q : Set X) ≃ₜ (j '' P : Set X) := (eQ.symm.trans k.symm).trans eP
  have h1 := (ContinuousMap.Homotopic.refl (⟨j, hj.continuous⟩ : C(N, X))).comp (hk.comp (ContinuousMap.Homotopic.refl (⟨eQ.symm.trans k.symm, (eQ.symm.trans k.symm).continuous⟩ : C((j '' Q : Set X), P))))
  have h2 : f.Homotopic (g.toHomotopyEquiv.trans h).toFun := by
    refine ContinuousMap.Homotopic.symm ?_
    convert h1 using 1
    · ext q; exact hh (g q)
    · ext q
      show (q : X) = j (k (k.symm (eQ.symm q)))
      rw [k.apply_symm_apply]; exact (congrArg Subtype.val (eQ.apply_symm_apply q)).symm
  obtain ⟨h', hh'⟩ := exists_hequiv_of_homotopic _ h2
  exact ⟨h', fun q => congrArg (fun u : C((j '' Q : Set X), X) => u q) hh'⟩

/-- **A slab in coordinates is a deformation retract as soon as its middle is a homotopy equivalence**: `GX.SliceHomotopy.slab_iff`, for a slab `N₀` of `N` with coordinates `Θ : P × ℝ → N` and an open embedding `j` of `N` in a normal space `X` in which the closed slab is closed. -/
theorem retract_of_collar {N X : Type*} [TopologicalSpace N] [TopologicalSpace X] [NormalSpace X] {j : N → X} (hj : IsOpenEmbedding j) {P N₀ : Set N} {Θ : P × ℝ → N} (h1 : IsOpenEmbedding Θ) (h2 : ∀ z, Θ (z, 0) = z) (h3 : Θ '' (univ ×ˢ Ioo (-1) 1) = N₀)
    (h4 : IsClosed (Θ '' (univ ×ˢ Icc (-1) 1))) (hcl : IsClosed (j '' closure N₀)) (h : IsHEquivInclusion (j '' P)) : IsStrongDeformationRetract (closure (j '' N₀)) ∧ IsWeakDeformationRetract (j '' N₀) := by
  let e : P ≃ₜ j '' P := hj.isEmbedding.homeomorphImage P
  let Ξ : (j '' P : Set X) × ℝ → X := fun q => j (Θ (e.symm q.1, q.2))
  have hΞ : IsOpenEmbedding Ξ := hj.comp (h1.comp (e.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding)
  have hb : ∀ J : Set ℝ, Ξ '' (univ ×ˢ J) = j '' (Θ '' (univ ×ˢ J)) := fun J => by
    ext y
    constructor
    · rintro ⟨q, ⟨-, hq⟩, rfl⟩; exact ⟨_, ⟨(e.symm q.1, q.2), ⟨trivial, hq⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨q, ⟨-, hq⟩, rfl⟩, rfl⟩; exact ⟨(e q.1, q.2), ⟨trivial, hq⟩, by simp [Ξ]⟩
  have h0 : ∀ z, Ξ (z, 0) = z := fun z => by
    show j (Θ (e.symm z, 0)) = z
    rw [h2]; exact congrArg Subtype.val (e.apply_symm_apply z)
  obtain ⟨k1, k2⟩ := slab_iff hΞ h0 (by rw [hb, ← closure_band h1.continuous h4, h3]; exact hcl)
  rw [hb, h3] at k1 k2
  exact ⟨k1.2 h, k2.2 h⟩

end Retraction

section Main

open GX.SingularChartStructure GX.SurgeryKey GX.AnnulusIso GX.SphHemiCone GX.EndsProjective GX.SurgeryExample GX.ParticleChart GX.SurgerySlice GX.SliceFlat GX.SmoothGraph GX.SmoothSlices GX.CylindricalRetract GX.AcausalSlice GX.SliceHomotopy
open GX.AnnulusNormalForm (leafSign)

universe u v w

section Total

variable {M : Type u} [TopologicalSpace M] {S : Type v} [TopologicalSpace S] {𝓐 : SingularKStructure (-1) M} {p₀ : M} {B : LiftedSingularHSStructure S} {φ : OpenPartialHomeomorph M (Susp S)} {θ : ℝ} [hθ0 : Fact (0 < θ)] {t₀ δ R : ℝ}
  {N : Type w} [TopologicalSpace N] {A₀ : SingularKStructure (-1) N} {ψ : OpenPartialHomeomorph N (ParticleSpace θ)} {Φ : offFutures B (φ p₀) → ParticleSpace θ} {C₁ M₁ : Opens M} {hp₁ : p₀ ∈ M₁} {Ψ : offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩) → N} {C : Causal.Causality N}

/-- What corresponds in `M̂` to a part of `N` off the open cones. -/
def corr (Ψ : offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩) → N) (T : Set N) : Set M := {y | ∃ y' : offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩), ((y' : M₁) : M) = y ∧ Ψ y' ∈ T}

theorem corr_eq (h : IsSurgery A₀ ψ (𝓐.restrictOpens M₁) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩) B (φ p₀) t₀ Φ Ψ) {Θ : N ≃ₜ M₁} (hΘ : ∀ y, Θ (Ψ y) = y) {T : Set N} (hT : ∀ z ∈ T, z ∈ ψ.source → ψ z ∈ closedParticleCones θ t₀ → z = ψ.symm (t₀, apex)) :
    corr Ψ T = (fun z => (Θ z : M)) '' T := by
  ext y
  constructor
  · rintro ⟨y', rfl, k⟩; exact ⟨_, k, by show ((Θ (Ψ y') : M₁) : M) = _; rw [hΘ]⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨y', rfl⟩ : z ∈ range Ψ := by
      rw [h.range]
      rintro ⟨k1, k2⟩
      have e := hT z hz k1 (particleCones_subset θ t₀ k2)
      have k2 : rad (ψ z).2 < |(ψ z).1 - t₀| := k2
      rw [e, ψ.right_inv h.mem] at k2
      have k2 : rad (apex : SphHemiCone θ) < |t₀ - t₀| := k2
      rw [sub_self, abs_zero] at k2
      exact absurd k2 (not_lt.2 (rad_nonneg _))
    exact ⟨y', by show _ = ((Θ (Ψ y') : M₁) : M); rw [hΘ], hz⟩

end Total

variable {M : Type u} [TopologicalSpace M] {S : Type v} [TopologicalSpace S] {𝓐 : SingularKStructure (-1) M} {p₀ : M} {B : LiftedSingularHSStructure S} {φ : OpenPartialHomeomorph M (Susp S)} {θ : ℝ} {S₀ : Set M}

/-- A topological manifold is locally compact. -/
theorem locallyCompactSpace_of_manifold {n : ℕ} {X : Type*} [TopologicalSpace X] (h : IsTopologicalManifold n X) : LocallyCompactSpace X := by
  refine ⟨fun x O hO => ?_⟩
  obtain ⟨e, he⟩ := h.exists_chart x
  obtain ⟨Q, hQ, hQs, hQc⟩ := local_compact_nhds (e.image_mem_nhds he (inter_mem hO (e.open_source.mem_nhds he)))
  have h1 : Q ⊆ e.target := hQs.trans (by rintro _ ⟨y, hy, rfl⟩; exact e.map_source hy.2)
  refine ⟨e.symm '' Q, ?_, ?_, hQc.image_of_continuousOn (e.continuousOn_symm.mono h1)⟩
  · have := e.symm.image_mem_nhds (e.map_source he) hQ
    rwa [e.left_inv he] at this
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hQs hq
    rw [e.left_inv hy.2]; exact hy.1

/-- **The first stage**: `M̂` with a slice `S₀` through its interaction, less the closed caps of a cylindrical `C₁ ⊆ U`, is obtained by the surgery from a spacetime `N` without interaction, in which there is a slice that corresponds to `S₀`. -/
theorem exists_stage [Fact (0 < θ)] [T2Space M] [SecondCountableTopology M] {t₀ : ℝ} {Φ : offFutures B (φ p₀) → ParticleSpace θ} (h : IsOneInteractionSpacetime 𝓐 p₀) (hB : IsLiftedSingularHSSurface S B) (hS : IsKeySphere B.toSingular θ) (hφ : 𝓐.IsIso (B.kSuspStructure (-1)) φ) (hp₀ : p₀ ∈ φ.source) (hx : φ p₀ ∈ (Susp.O : Set (Susp S)))
    (hS₀ : IsInteractionSlice 𝓐 B φ p₀ S₀) (key : IsKeyEmbedding B (φ p₀) t₀ Φ)
    (hcores : ∀ O ∈ 𝓝 (φ p₀), ∃ r₀, 0 < r₀ ∧ r₀ < Real.pi / 2 ∧ ∀ δ R, 0 < δ → δ < R → R ≤ r₀ → ∃ ρ₀ X, IsCore B (φ p₀) t₀ Φ δ R ρ₀ X ∧ {z : Susp S | z.r ≤ ρ₀ z.dir} ⊆ O) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (A₀ : SingularKStructure (-1) N) (C : Causal.Causality N) (ψ : OpenPartialHomeomorph N (ParticleSpace θ)) (C₁ M₁ : Opens M) (hp₁ : p₀ ∈ M₁) (Ψ : offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩) → N) (S₁ : Set N) (δ R : ℝ) (ρ₀ : S → ℝ≥0),
      IsSingularAdSSpacetime N A₀ ∧ T2Space N ∧ SecondCountableTopology N ∧ IsStage 𝓐 φ B p₀ t₀ Φ C₁ M₁ hp₁ A₀ C ψ Ψ S₁ ∧ corr Ψ S₁ = S₀ ∧ Nonempty (S₁ ≃ₜ S₀) ∧
        0 < δ ∧ δ < R ∧ δ < Real.pi / 2 ∧ IsStar B (φ p₀) t₀ Φ δ ρ₀ ∧ φ '' C₁ = {z : Susp S | z.r < ρ₀ z.dir} ∧ ψ.target = {w | |w.1 - t₀| < δ ∧ rad w.2 < R} := by
  have hA := hS.regular
  haveI : CompactSpace S := hA.sphere.some.symm.compactSpace
  obtain ⟨U, hU, hUo, hpU⟩ := mem_nhds_iff.1 hS₀.cones
  have hO : φ '' (U ∩ φ.source) ∈ 𝓝 (φ p₀) := (φ.isOpen_image_of_subset_source (hUo.inter φ.open_source) inter_subset_right).mem_nhds ⟨p₀, ⟨hpU, hp₀⟩, rfl⟩
  obtain ⟨r, r1, r2, r3⟩ := hcores _ hO
  obtain ⟨ρ₀, X, hc, hKO⟩ := r3 (r / 2) r (half_pos r1) (half_lt_self r1) le_rfl
  have hKφ : {z : Susp S | z.r ≤ ρ₀ z.dir} ⊆ φ.symm.source := hKO.trans (by rintro _ ⟨y, hy, rfl⟩; exact φ.map_source hy.2)
  have hKc : IsClosed (φ.symm '' {z : Susp S | z.r ≤ ρ₀ z.dir}) := ((isCompact_star hc.star.cont).image_of_continuousOn (φ.symm.continuousOn.mono hKφ)).isClosed
  let C₁ : Opens M := ⟨φ.source ∩ φ ⁻¹' {z : Susp S | z.r < ρ₀ z.dir}, φ.isOpen_inter_preimage hc.cyl.1⟩
  have hCφ : (C₁ : Set M) ⊆ φ.source := inter_subset_left
  have hcl' : closure (C₁ : Set M) ⊆ φ.symm '' {z : Susp S | z.r ≤ ρ₀ z.dir} := closure_minimal (fun y hy => ⟨φ y, (le_of_lt hy.2 : (φ y).r ≤ ρ₀ (φ y).dir), φ.left_inv hy.1⟩) hKc
  have hcl : closure (C₁ : Set M) ⊆ U ∩ φ.source := hcl'.trans (by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hKO hz
    rw [φ.left_inv hy.2]; exact hy)
  have him : φ '' C₁ = {z : Susp S | z.r < ρ₀ z.dir} := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy.2
    · intro hz
      have hz : z.r < ρ₀ z.dir := hz
      obtain ⟨y, hy, rfl⟩ := hKO (show z ∈ {z : Susp S | z.r ≤ ρ₀ z.dir} from hz.le)
      exact ⟨y, ⟨hy.2, hz⟩, rfl⟩
  have hcaps : IsClosed (frontier (C₁ : Set M) ∩ φ ⁻¹' closedCones B) := (φ.continuousOn.mono (frontier_subset_closure.trans (hcl.trans inter_subset_right))).preimage_isClosed_of_isClosed isClosed_frontier (isClosed_closedCones hA)
  let M₁ : Opens M := ⟨(frontier (C₁ : Set M) ∩ φ ⁻¹' closedCones B)ᶜ, hcaps.isOpen_compl⟩
  have hCM : C₁ ≤ M₁ := fun y hy h2 => by
    have := h2.1; rw [C₁.isOpen.frontier_eq] at this; exact this.2 hy
  have hfr : frontier (C₁ : Set M) ∩ φ ⁻¹' closedCones B ⊆ frontier (M₁ : Set M) := fun y hy => by
    rw [M₁.isOpen.frontier_eq]; exact ⟨closure_mono hCM (frontier_subset_closure hy.1), fun h => h hy⟩
  have hpC : p₀ ∈ C₁ := ⟨hp₀, by show (φ p₀).r < _; rw [show (φ p₀).r = 0 from hx]; exact hc.star.pos _⟩
  have hcone : ∀ y ∈ S₀, y ∈ closure (C₁ : Set M) → φ y ∈ closedCones B → y = p₀ := fun y hy hy' => hU (hcl hy').1 hy
  have hSM : S₀ ⊆ M₁ := fun y hy h2 => by
    have e := hcone y hy (frontier_subset_closure h2.1) h2.2
    have := h2.1; rw [C₁.isOpen.frontier_eq, e] at this; exact this.2 hpC
  let V : Opens (ParticleSpace θ) := ⟨{w | |w.1 - t₀| < r / 2 ∧ rad w.2 < r}, (isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const).inter (isOpen_lt (continuous_rad.comp continuous_snd) continuous_const)⟩
  obtain ⟨-, h0, k⟩ := example_slice h hB hS hφ hp₀ hS₀
  obtain ⟨N, tN, A₀, n1, n2, -, n3, ψ, Ψ, n4, n5, ⟨C, n6⟩, n7⟩ := ((k t₀).2 Φ key).1 C₁ M₁ hpC hCM hCφ (conesClosed_of_caps hA (hcl.trans inter_subset_right) hfr) hSM (fun y hy hy' => hcone y hy (subset_closure hy')) V (fun z => by rw [him]; exact hc.tube z)
  have n8 := n7 C n6
  have e : corr Ψ (carried Ψ (Subtype.val ⁻¹' S₀)) = S₀ := by
    ext y
    constructor
    · rintro ⟨y', rfl, y'', k1, k2⟩
      rw [← n5.emb.embedding.injective k2]; exact k1
    · intro hy
      have hoff : (⟨y, hSM hy⟩ : M₁) ∈ offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hCM hpC⟩) := fun k => by
        have k1 := (mem_localChart_source hCφ).1 k.1
        have e := hcone y hy (subset_closure k1) (compl_offFutures_subset hB hx k.2)
        have k2 : φ y ∉ offFutures B (φ p₀) := k.2
        rw [e] at k2; exact k2 (vertex_mem_offFutures hB hx)
      exact ⟨⟨_, hoff⟩, rfl, ⟨_, hoff⟩, hy, rfl⟩
  exact ⟨N, tN, A₀, C, ψ, C₁, M₁, hCM hpC, Ψ, carried Ψ (Subtype.val ⁻¹' S₀), r / 2, r, ρ₀, n1, n1.1.t2Space, n3, ⟨n5, hpC, hCM, hCφ, n2, n6, n8.closed, n8.edgeless, n8.acausal, n8.mem, n8.cones, by
    have : IsClosed (corr Ψ (carried Ψ (Subtype.val ⁻¹' S₀))) := by rw [e]; exact hS₀.closed
    exact this⟩, e, n8.homeo, half_pos r1, half_lt_self r1, by linarith, hc.star, him, n4⟩

section Agree

variable [hθ0 : Fact (0 < θ)] {t₀ δ R : ℝ} {N : Type w} [TopologicalSpace N] {A₀ : SingularKStructure (-1) N} {ψ : OpenPartialHomeomorph N (ParticleSpace θ)} {Φ : offFutures B (φ p₀) → ParticleSpace θ} {C₁ M₁ : Opens M} {hp₁ : p₀ ∈ M₁} {Ψ : offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩) → N}
  {E E' : Susp S → ParticleSpace θ} {ρ₀ ρ₁ : S → ℝ≥0} {X : Bool → Set (Susp S)} {N₀ : Set N} {Y : Bool → Set N} {Λ : underCaps ψ t₀ δ → M₁}
variable (K : IsStep 𝓐 A₀ ψ B Φ Ψ t₀ δ R E ρ₀ X N₀ Y Λ)
include K

theorem IsStep.image_C₂ : φ '' K.C₂ = {z : Susp S | z.r < ρ₀ z.dir} := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy.2
  · intro hz
    have hz : z.r < ρ₀ z.dir := hz
    obtain ⟨y, hy, rfl⟩ := K.small (show z ∈ {z : Susp S | z.r ≤ ρ₀ z.dir} from hz.le)
    exact ⟨y, ⟨K.subφ hy, hz⟩, rfl⟩

theorem IsStep.subChart_target (p : (⟨N₀, K.isOpen⟩ : Opens N)) : (subChart ψ (tubeOpens ψ t₀ δ R) ⟨N₀, K.isOpen⟩ p).target = {w | |w.1 - t₀| < δ ∧ rad w.2 < R} := by
  have hD : (tubeOpens ψ t₀ δ R : Set N) ⊆ ψ.source := fun z hz => hz.1
  rw [GX.SurgerySlab.subChart_target hD K.tube]
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩; exact hz.2
  · intro hw
    have h1 := (K.flat w (by linarith [hw.1, K.δR, K.δpos]) (by linarith [hw.2, K.δpos])).1
    exact ⟨ψ.symm w, ⟨ψ.map_target h1, by rw [ψ.right_inv h1]; exact hw⟩, ψ.right_inv h1⟩

/-- The embedding `Λ` of a step is the restriction of the homeomorphism given by an extension `E'` of the change of the cones. -/
theorem IsStep.eq_total {Θ : N ≃ₜ M₁} (h1 : ∀ y, Θ (Ψ y) = y) (h2 : ∀ z, z ∈ closedCones B → z.r < ρ₁ z.dir → Θ (ψ.symm (E' z)) = (localChart φ C₁ M₁ ⟨p₀, hp₁⟩).symm z) (h3 : ∀ z ∈ closedCones B, z.r ≤ ρ₀ z.dir → E' z = E z) (h01 : ∀ q, ρ₀ q < ρ₁ q) (w : underCaps ψ t₀ δ) : Λ w = Θ w := by
  set y := Λ w with hy
  by_cases k : y ∈ offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩)
  · have e : w = ⟨Ψ ⟨y, k⟩, K.off_underCaps _⟩ := K.emb.injective (by rw [K.map_off])
    have e' : (w : N) = Ψ ⟨y, k⟩ := congrArg Subtype.val e
    rw [e', h1]
  · obtain ⟨k1, k2⟩ := ((K.mem_range y).1 ⟨w, rfl⟩).resolve_left k
    have k := not_not.1 k
    have k3 : φ y ∉ offFutures B (φ p₀) := k.2
    have k4 := compl_offFutures_subset K.hB K.hx k3
    have k5 : ψ.symm (E (φ y)) ∈ underCaps ψ t₀ δ := fun a _ => by
      obtain ⟨e1, -, e3, -⟩ := K.cone_height k4 k2
      rw [ψ.right_inv e1]; exact e3
    have k6 : (localChart φ C₁ M₁ ⟨p₀, hp₁⟩).symm (φ y) = y := (localChart φ C₁ M₁ ⟨p₀, hp₁⟩).left_inv k1
    have e : w = ⟨ψ.symm (E (φ y)), k5⟩ := K.emb.injective (by rw [K.map_cone _ k4 k2, k6])
    have e' : (w : N) = ψ.symm (E (φ y)) := congrArg Subtype.val e
    rw [e', ← h3 _ k4 k2, h2 _ k4 (k2.trans_lt (h01 _)), k6]

theorem IsStep.pulled_eq {Θ : N ≃ₜ M₁} (h : ∀ w : underCaps ψ t₀ δ, Λ w = Θ w) {T : Set N} (hT : T ⊆ closure N₀) : pulled Λ T = (fun z => (Θ z : M)) '' T := by
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, by rw [h]⟩
  · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, K.closure_subset (hT hz)⟩, hz, by rw [h]⟩

end Agree

/-- **The converse of the surgery, with the slab of the printed surgery** (`bbsprop:example`, l.3019–3029, l.3053–3059, l.3062–3071), a space-like slice through the interaction being given. `M̂`, `p₀`, `φ`, `Σ`, `θ` as in `GX.SurgeryExample.example_surgery`, `M̂` second countable; `S₀` a slice through `p₀` (`GX.SurgerySlice.IsInteractionSlice`).
Then `φ p₀` is the vertex, `θ > 0`, and for every `t₀` there are an embedding `Φ` as in the key lemma and a singular AdS spacetime `M⁰` without interaction, with particles only, `C` its Causality of record, **`M⁰ ≃ₜ S₀ × ℝ`**, with a chart `ψ` into `𝒫_θ` about a point `p`, `ψ p = (t₀, c)`, of one of its lines, and a closed, edgeless, acausal slice `≃ₜ S₀` through `p` (l.3046), such that in every neighbourhood `U` of `p₀`, for all `0 < δ < R` small, there are an open `C₀ ∋ p₀` with its closure in `U`, and an open `M' ⊇ C₀` of `M̂`, with:
* `IsSlabPair`: **`M' ≃ₜ S₀ × ℝ`; the frontier of `M'` is `S₋′ ∪ S₊′`, two disjoint closed space-like surfaces of `M̂`, `C^∞` off the lines, `≃ₜ S₀`, which contain the closed caps of `C₀`**; `φ(C₀)` is cylindrical about the vertex of `e(Σ)` for its own time-like curves; in `M⁰` the tube `C = {|t − t₀| < δ, σ < R}` of `ψ` is cylindrical at `p`, its slices being the frontier of an open slab `N₀ ≃ₜ S₀ × ℝ` that contains `C`;
* **the closure of `N₀` is a strong deformation retract of `M⁰`, and `N₀` a weak one** (l.3053, DEC-291);
* **`M'` is obtained from `N₀` by the surgery that replaces `C` by `C₀`** (`GX.SurgeryExample.IsSurgery`); what is glued to `C₀` is `N₀ ∖ (I⁺(p) ∪ I⁻(p))`, the future and the past of record of `p` in `M⁰` (l.3055–3057);
* **if the inclusion of `S₀` in `M̂` is a homotopy equivalence, the closure of `M'` is a strong deformation retract of `M̂`, and `M'` a weak one** (l.3084, DEC-291). -/
theorem example_slab [SecondCountableTopology M] (h : IsOneInteractionSpacetime 𝓐 p₀) (hB : IsLiftedSingularHSSurface S B) (hS : IsKeySphere B.toSingular θ) (hφ : 𝓐.IsIso (B.kSuspStructure (-1)) φ) (hp₀ : p₀ ∈ φ.source) (hS₀ : IsInteractionSlice 𝓐 B φ p₀ S₀) :
    φ p₀ ∈ (Susp.O : Set (Susp S)) ∧ ∃ h0 : 0 < θ, haveI : Fact (0 < θ) := ⟨h0⟩
      ∀ t₀ : ℝ, ∃ Φ : offFutures B (φ p₀) → ParticleSpace θ, IsKeyEmbedding B (φ p₀) t₀ Φ ∧
        ∃ (M₀ : Type u) (_ : TopologicalSpace M₀) (A₀ : SingularKStructure (-1) M₀) (C : Causal.Causality M₀) (ψ : OpenPartialHomeomorph M₀ (ParticleSpace θ)),
          IsSingularAdSSpacetime M₀ A₀ ∧ A₀.IsParticleStructure ∧ (∀ z, ¬ A₀.IsInteraction z) ∧ C.toPrecausality = A₀.precausality ∧ Nonempty (M₀ ≃ₜ S₀ × ℝ) ∧ A₀.IsIso (particleStructure θ) ψ ∧ (t₀, apex) ∈ ψ.target ∧
          (∃ S₁ : Set M₀, ψ.symm (t₀, apex) ∈ S₁ ∧ IsClosed S₁ ∧ A₀.IsEdgeless S₁ ∧ C.IsAcausal S₁ ∧ Nonempty (S₁ ≃ₜ S₀)) ∧
          ∀ U ∈ 𝓝 p₀, ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ δ R, 0 < δ → δ < R → R ≤ r₀ → ∃ (C₀ M' : Opens M) (N₀ : Opens M₀) (Sm Sp : Set M₀) (Y : Bool → Set M), IsSlabPair S₀ 𝓐 φ B p₀ t₀ δ R A₀ C ψ C₀ M' N₀ Sm Sp Y ∧ closure (C₀ : Set M) ⊆ U ∧
            (IsStrongDeformationRetract (closure (N₀ : Set M₀)) ∧ IsWeakDeformationRetract (N₀ : Set M₀)) ∧
            (∃ (hp : p₀ ∈ M') (hpN : ψ.symm (t₀, apex) ∈ N₀) (Ψ : offCones B (φ p₀) (localChart φ C₀ M' ⟨p₀, hp⟩) → N₀), IsSurgery (A₀.restrictOpens N₀) (subChart ψ (tubeOpens ψ t₀ δ R) N₀ ⟨_, hpN⟩) (𝓐.restrictOpens M') (localChart φ C₀ M' ⟨p₀, hp⟩) B (φ p₀) t₀ Φ Ψ ∧
              ∀ z : N₀, z ∈ range Ψ ↔ (z : M₀) ∉ C.Iplus ⊤ {ψ.symm (t₀, apex)} ∪ C.Iminus ⊤ {ψ.symm (t₀, apex)}) ∧
            (IsHEquivInclusion S₀ → IsStrongDeformationRetract (closure (M' : Set M)) ∧ IsWeakDeformationRetract (M' : Set M)) := by
  haveI := h.spacetime.1.t2Space
  haveI : LocallyCompactSpace M := locallyCompactSpace_of_manifold h.spacetime.1
  have hx := h.interaction.map_mem_O hB hφ hp₀
  have hA := hS.regular
  obtain ⟨T, Hm, Hp, Cm, Cp, f, hP, hf, he, hθ⟩ := hS.angle
  obtain ⟨h0, -⟩ := iso_suspension hA hP hf he hθ
  haveI : Fact (0 < θ) := ⟨h0⟩
  refine ⟨hx, h0, fun t₀ => ?_⟩
  obtain ⟨Φ, key, hcores⟩ := exists_cores hB hS hx t₀
  refine ⟨Φ, key, ?_⟩
  -- the first stage
  obtain ⟨N, tN, A₀, C, ψ, C₁, M₁, hp₁, Ψ, S₁, δ₀, R₀, ρ₀, a1, a2, a3, st, a4, a5, a6, a7, a8, a9, a10, a11⟩ := exists_stage h hB hS hφ hp₀ hx hS₀ key hcores
  haveI := a2; haveI := a3
  obtain ⟨E₀, hE₀⟩ := a9.exists_isConeChange hB hS hx key a6 a8
  obtain ⟨Θ₀, hΘ₀, -⟩ := exists_total st.surg hB hA hx hE₀ a7 (by ext z; rw [mem_localChart_target st.subφ st.C_sub, a10]) a11
  -- the spacetime `M⁰`, a slab of `N`
  obtain ⟨S', G, s1, s2, s4, sk, s5, g1, g2, r₁', b0', b1⟩ := st.exists_isStep hB hS hx hφ hcores a5 (Filter.univ_mem : (univ : Set M) ∈ 𝓝 p₀)
  obtain ⟨r₁, b0, b2, b3⟩ : ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ r₁' ∧ r₁ ≤ 1 := ⟨min r₁' 1, lt_min b0' one_pos, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨E₁, ρ₁, X₁, N₁, Y₁, Λ₁, K, n1, n2, n3, n5, n6, n7, Ω₁, i1, i2, i3, -⟩ := b1 (r₁ / 2) r₁ (half_pos b0) (half_lt_self b0) b2
  obtain ⟨hp₂, hpN, Ψ₂, st₂, q⟩ := K.exists_isStage st g1 g2 n3 s1 s2 s5 n5 n6
  have hS2 : Nonempty ((Subtype.val ⁻¹' S' : Set (⟨N₁, K.isOpen⟩ : Opens N)) ≃ₜ S₀) := by
    obtain ⟨e⟩ := s4
    refine ⟨Homeomorph.trans ?_ e⟩
    exact { toFun := fun y => ⟨y.1, y.2⟩, invFun := fun y => ⟨⟨y.1, n5 y.2⟩, y.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
            continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  have hpart := st₂.particle
  -- `M⁰` is a slab about the image of `S'`, so the inclusion of this slice in `M⁰` is a homotopy equivalence
  haveI : LocallyCompactSpace (⟨N₁, K.isOpen⟩ : Opens N) := locallyCompactSpace_of_manifold (IsSingularKSpacetime.restrictOpens a1 _).1
  have hN₁ : IsHEquivInclusion (Subtype.val ⁻¹' S' : Set (⟨N₁, K.isOpen⟩ : Opens N)) := by
    obtain ⟨e, he⟩ := exists_hequiv_level i1.isEmbedding i2 (J := Ioo (-1) 1) (by norm_num) fun t ht s hs =>
      abs_lt.1 (by rw [abs_mul, abs_of_nonneg ht.1]; exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt (abs_lt.2 hs))
    let j : (Subtype.val ⁻¹' S' : Set (⟨N₁, K.isOpen⟩ : Opens N)) ≃ₜ S' :=
      { toFun := fun y => ⟨y.1, y.2⟩, invFun := fun y => ⟨⟨y.1, n5 y.2⟩, y.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
    exact ⟨(j.toHomotopyEquiv.trans e).trans (Homeomorph.setCongr i3).toHomotopyEquiv, fun w => Subtype.ext (he (j w))⟩
  have hδ₁ : r₁ / 2 < Real.pi / 2 := by linarith [Real.pi_gt_three]
  refine ⟨(⟨N₁, K.isOpen⟩ : Opens N), inferInstance, A₀.restrictOpens ⟨N₁, K.isOpen⟩, sub C ⟨N₁, K.isOpen⟩, _, IsSingularKSpacetime.restrictOpens a1 _, hpart, isInteraction_false hpart, st₂.caus, n1.homeo, st₂.surg.iso, st₂.surg.mem, ⟨_, st₂.mem, st₂.closed, st₂.edgeless, st₂.acausal, hS2⟩, fun U hU => ?_⟩
  obtain ⟨S'', G', t1, t2, t4, tk, t5, g1', g2', r₂, c0, c1⟩ := st₂.exists_isStep hB hS hx hφ hcores hS2 hU
  refine ⟨min r₂ (r₁ / 2), lt_min c0 (half_pos b0), fun δ R hδ hδR hR => ?_⟩
  obtain ⟨E₂, ρ₂, X₂, N₂, Y₂, Λ₂, K₂, m1, m2, m3, m5, m6, m7, Ω, o1, o2, o3, o4⟩ := c1 δ R hδ hδR (hR.trans (min_le_left _ _))
  obtain ⟨k1, k2⟩ := K₂.isSlabPair g1' g2' m3 st₂.memC m1 m2 m7
  obtain ⟨hp₃, hpN₃, Ψ₃, st₃, -⟩ := K₂.exists_isStage st₂ g1' g2' m3 t1 t2 t5 m5 m6
  have hN₂ : IsStrongDeformationRetract (closure N₂) ∧ IsWeakDeformationRetract N₂ := by
    have h1 := isHEquivInclusion_image (j := id) IsEmbedding.id tk (by rw [image_id]; exact hN₁)
    have h2 := retract_of_collar (j := id) IsOpenEmbedding.id o1 o2 o3 o4 (by rw [image_id]; exact isClosed_closure) h1
    rwa [image_id] at h2
  refine ⟨K₂.C₂, K₂.M₂, ⟨N₂, K₂.isOpen⟩, Y₂ false, Y₂ true, _, k1, k2, hN₂, ⟨hp₃, hpN₃, Ψ₃, st₃.surg, fun z => ?_⟩, fun hh => ?_⟩
  · rw [← isSurgery_cones_eq st₂.surg st₂.caus K.δR (K.subChart_target _), st₃.surg.range, mem_compl_iff, not_iff_not]
    have hD : (tubeOpens (subChart ψ (tubeOpens ψ t₀ (r₁ / 2) r₁) ⟨N₁, K.isOpen⟩ ⟨_, hpN⟩) t₀ δ R : Set (⟨N₁, K.isOpen⟩ : Opens N)) ⊆ (subChart ψ (tubeOpens ψ t₀ (r₁ / 2) r₁) ⟨N₁, K.isOpen⟩ ⟨_, hpN⟩).source := fun z hz => hz.1
    exact ⟨fun k => ⟨((mem_subChart_source hD).1 k.1).1, k.2⟩, fun k => ⟨(mem_subChart_source hD).2 (K₂.mem_tube z.2 k.1 (particleCones_subset θ t₀ k.2)).1, k.2⟩⟩
  -- the homeomorphism of `M⁰` on the slab of `M̂`, equal to `Λ₂` on the closure of `N₂`
  have h01 : ∀ q, ρ₂ q < ρ₁ q := fun q => by
    have hpos := K₂.core.star.pos q
    have h1 : Susp.mk (q, ρ₂ q) ∈ {z : Susp S | z.r ≤ ρ₂ z.dir} := by
      show ρ₂ q ≤ ρ₂ (Susp.mk (q, ρ₂ q)).dir; rw [Susp.dir_mk_of_pos hpos]
    have h2 := K₂.small h1
    rw [K.image_C₂] at h2
    have h2 : ρ₂ q < ρ₁ (Susp.mk (q, ρ₂ q)).dir := h2
    rwa [Susp.dir_mk_of_pos hpos] at h2
  obtain ⟨E', hE', hEE⟩ := K₂.change.exists_extend K₂.core.star K.core.star hB hS hx key hδ (hδR.trans_le (hR.trans (min_le_right _ _))) hδ₁ h01
  obtain ⟨Θ, hΘ1, hΘ2⟩ := exists_total st₂.surg hB hA hx hE' K.δR (by ext z; rw [mem_localChart_target st₂.subφ st₂.C_sub, K.image_C₂]) (K.subChart_target _)
  have hag := K₂.eq_total hΘ1 hΘ2 hEE h01
  have hj : IsOpenEmbedding fun z => (Θ z : M) := K.M₂.isOpen.isOpenEmbedding_subtypeVal.comp Θ.isOpenEmbedding
  -- the slices of `M̂`
  have hh1 : IsHEquivInclusion (corr Ψ S') := by
    rw [corr_eq st.surg hΘ₀ s5]
    refine isHEquivInclusion_image (IsEmbedding.subtypeVal.comp Θ₀.isEmbedding) sk ?_
    have := corr_eq st.surg hΘ₀ st.cones
    rw [a4] at this
    exact this ▸ hh
  have hh2 : corr Ψ₂ (Subtype.val ⁻¹' S') = corr Ψ S' := q
  rw [← hh2, corr_eq st₂.surg hΘ1 st₂.cones] at hh1
  have hh3 := isHEquivInclusion_image hj.isEmbedding tk hh1
  have e1 : (K₂.M₂ : Set M) = (fun z => (Θ z : M)) '' N₂ := K₂.pulled_eq hag subset_closure
  have e2 : closure (K₂.M₂ : Set M) = (fun z => (Θ z : M)) '' closure N₂ := (K₂.frontier_pulled g1' g2' m3).1.trans (K₂.pulled_eq hag subset_rfl)
  rw [e1]
  exact retract_of_collar hj o1 o2 o3 o4 (by rw [← e2]; exact isClosed_closure) hh3

/-- **Instance, with a true interaction**: every `θ ∈ ]0, 2π[`, `M̂ = e(Σ) ≃ₜ ℂ × ℝ`, `Σ` the double of a triangle of `HS²` with one future vertex and two past ones (l.2844–2848): two particles collide and produce one, of angle `θ`. All the hypotheses of `example_slab` hold, the inclusion of the slice `S₀ ≃ₜ ℂ` is a homotopy equivalence. The part of the conclusion on `M̂` is repeated, for `ℂ` in the place of `S`; the rest is `example_slab` applied to these data. -/
theorem instance_slab {θ : ℝ} (h0 : 0 < θ) (h2 : θ < 2 * Real.pi) : haveI : Fact (0 < θ) := ⟨h0⟩
    ∃ (T : HSTri.HSTriangle) (B : LiftedSingularHSStructure HSTri.Dbl) (x : Susp HSTri.Dbl) (S₀ : Set (Susp HSTri.Dbl)), 2 * T.angle 0 = θ ∧ B.toSingular = T.double ∧ Nonempty (Susp HSTri.Dbl ≃ₜ ℂ × ℝ) ∧ Nonempty (S₀ ≃ₜ ℂ) ∧
      (SecondCountableTopology (Susp HSTri.Dbl) ∧ IsOneInteractionSpacetime (B.kSuspStructure (-1)) x ∧ IsLiftedSingularHSSurface HSTri.Dbl B ∧ IsKeySphere B.toSingular θ ∧ (B.kSuspStructure (-1)).IsIso (B.kSuspStructure (-1)) (OpenPartialHomeomorph.refl (Susp HSTri.Dbl)) ∧ x ∈ (OpenPartialHomeomorph.refl (Susp HSTri.Dbl)).source ∧
        IsInteractionSlice (B.kSuspStructure (-1)) B (OpenPartialHomeomorph.refl (Susp HSTri.Dbl)) x S₀ ∧ IsHEquivInclusion S₀) ∧
      ∀ U ∈ 𝓝 x, ∃ M' : Opens (Susp HSTri.Dbl), x ∈ M' ∧ Nonempty (M' ≃ₜ ℂ × ℝ) ∧ IsStrongDeformationRetract (closure (M' : Set (Susp HSTri.Dbl))) ∧ IsWeakDeformationRetract (M' : Set (Susp HSTri.Dbl)) ∧
        ∃ (Y : Bool → Set (Susp HSTri.Dbl)) (C₀ : Opens (Susp HSTri.Dbl)), x ∈ C₀ ∧ C₀ ≤ M' ∧ closure (C₀ : Set (Susp HSTri.Dbl)) ⊆ U ∧ frontier (M' : Set (Susp HSTri.Dbl)) = Y false ∪ Y true ∧ Disjoint (Y false) (Y true) ∧
          ∀ b, IsSmoothSpacelikeSurface (B.kSuspStructure (-1)) (Y b) ∧ Nonempty (Y b ≃ₜ ℂ) ∧ frontier (C₀ : Set (Susp HSTri.Dbl)) ∩ B.causHull b ⊆ Y b := by
  haveI : Fact (0 < θ) := ⟨h0⟩
  obtain ⟨T, B, x, S₀, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, ⟨e⟩, ⟨e'⟩⟩ := HSTri.instance_slice_triangle h0 h2
  haveI : ContractibleSpace (Susp HSTri.Dbl) := e'.contractibleSpace
  haveI : ContractibleSpace S₀ := e.contractibleSpace
  haveI := a6
  have hh : IsHEquivInclusion S₀ := isHEquivInclusion_of_contractible
  refine ⟨T, B, x, S₀, a1, a2, ⟨e'⟩, ⟨e⟩, ⟨a6, a7, a3, a5, a8, a9, a10, hh⟩, fun U hU => ?_⟩
  obtain ⟨-, _, k⟩ := example_slab a7 a3 a5 a8 a9 a10
  obtain ⟨Φ, -, M₀, _, A₀, C, ψ, -, -, -, -, -, -, -, -, m⟩ := k 0
  obtain ⟨r₀, r1, r2⟩ := m U hU
  obtain ⟨C₀, M', N₀, Sm, Sp, Y, p1, p2, -, -, p3⟩ := r2 (r₀ / 2) r₀ (half_pos r1) (half_lt_self r1) le_rfl
  obtain ⟨q1, q2⟩ := p3 hh
  exact ⟨M', p1.C_sub p1.mem, p1.homeo.map fun t => t.trans (e.prodCongr (Homeomorph.refl ℝ)), q1, q2, Y, C₀, p1.mem, p1.C_sub, p2, p1.frontier_eq, p1.disjoint, fun b => ⟨p1.smooth b, (p1.homeo_slice b).map fun t => t.trans e, p1.caps b⟩⟩

end Main

end GX.SurgerySlab
