import Benzecri.Chapter3.Dualite
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.PSeries

/-!
# `Benzecri.Chapter3.DualiteForme` — Chapter 3 § 3, Prop. 1: the exact hypothesis on the form

J.-P. Benzécri, *Sur les variétés localement affines et localement projectives*, Bull. SMF 88
(1960) 229–332, Chapter 3 § 3, journal p. 269; transcription
`papers/benzecri/legacy/labeled/benzecri1960_ch3.tex`. Target T-bz-c3-oq160-forms. `D`, `D′`, `HypD`
and the marks are in `Benzecri/Chapter3/Dualite.lean`.

* `bzprop:c3s3p1_dualite_biunivoque` — `benzecri1960_ch3.tex:685` (Prop. 1), marked in `Dualite.lean`:
  `prop1_iff`, for two Hausdorff locally convex spaces and a separately continuous form (the
  hypotheses of (b)), Prop. 1 holds iff `HypD` does: `HypD` is the weakest hypothesis on the form.
  `prop1_fails_l2`, on `ℓ²` with `⟨x, y⟩ = (x | T y)`, `T = diag(1/(n+1))`: the two spaces are
  semi-reflexive, the form is separately continuous and separating, and Prop. 1 fails.
* `bzprop:c3s3p2_dual_fermeture` — `benzecri1960_ch3.tex:698` (Prop. 2), marked there: 2° fails for
  the same form, `prop1_fails_l2`.

> **Proposition 1.** Soient $E$, $E'$ deux espaces vectoriels topologiques semi-réflexifs mis en
> dualité par une application bilinéaire notée $\langle m, m'\rangle$, $m\in E$, $m'\in E'$. la
> correspondance $D$ définie en (*a*) est une application biunivoque de $C(S(E))$ sur
> $C(S(E'))$, et $D'$ est l'application réciproque.

## SCOPE (disclosed)

* The text does not define « mis en dualité ». `prop1_fails_l2` refutes Props. 1 and 2 2° only if the
  words mean a separating, separately continuous form and nothing on the topologies.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set

namespace Benzecri

namespace Sphere

section Exact

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

private theorem vide_mem_CS [TopologicalSpace E] : (∅ : Set (Sphere E)) ∈ CS E := by
  refine ⟨?_, isClosed_empty⟩
  show Convex ℝ (insert 0 (F (∅ : Set (Sphere E))))
  simp

/-- If `D′ ∘ D = id` on `C(S(E))`, each continuous form on `E` is `⟨·, m′⟩` for some `m′`. -/
theorem exists_of_D'_D [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (B : E →ₗ[ℝ] E' →ₗ[ℝ] ℝ) (h : ∀ W ∈ CS E, D' B (D B W) = W) (f : StrongDual ℝ E) :
    ∃ m' : E', ∀ m : E, B m m' = f m := by
  by_cases hf : f = 0
  · exact ⟨0, fun m => by simp [hf]⟩
  obtain ⟨u, hu⟩ : ∃ u, f u ≠ 0 := by
    by_contra! hc; exact hf (ContinuousLinearMap.ext hc)
  have hW : D (evalPairing E).flip {mk f hf} ∈ CS E :=
    ⟨claim_a_convexPart _ _, isClosed_D _ (fun m => by exact m.continuous) _⟩
  have hWe : D (evalPairing E).flip {mk f hf} = closedHemisphere (f : Module.Dual ℝ E) :=
    D_singleton _ hf
  rw [hWe] at hW
  obtain ⟨w, hw⟩ : ∃ w, f w < 0 := by
    rcases lt_or_gt_of_ne hu with h1 | h1
    · exact ⟨u, h1⟩
    · exact ⟨-u, by simpa using h1⟩
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have h1 : mk w hw0 ∉ D' B (D B (closedHemisphere (f : Module.Dual ℝ E))) := by
    rw [h _ hW, mk_mem_closedHemisphere]; exact not_le.2 hw
  rw [mk_mem_D'] at h1
  push Not at h1
  obtain ⟨y, hy, hyw⟩ := h1
  rw [F_D] at hy
  have hpos : ∀ m, 0 ≤ f m → 0 ≤ B m y := by
    intro m hm
    by_cases hm0 : m = 0
    · simp [hm0]
    · exact hy.1 m ⟨hm0, by rw [mk_mem_closedHemisphere]; exact hm⟩
  have hker : ∀ m, f m = 0 → B m y = 0 := fun m hm =>
    le_antisymm (by simpa using hpos (-m) (by simp [hm])) (hpos m hm.ge)
  have hprop : ∀ m, f w * B m y = f m * B w y := by
    intro m
    have := hker (f w • m - f m • w) (by simp [mul_comm])
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at this
    linarith
  refine ⟨(f w / B w y) • y, fun m => ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_eq_mul_div, hprop m, mul_div_assoc, div_self hyw.ne, mul_one]

/-- If `D` and `D′` are inverse to each other on the closed convex parts, (c) holds for `E`. -/
theorem identifiesDual_of_inv [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [TopologicalSpace E'] (B : E →ₗ[ℝ] E' →ₗ[ℝ] ℝ) (hc : ∀ m', Continuous fun m => B m m')
    (h : ∀ W ∈ CS E, D' B (D B W) = W) (h' : ∀ W' ∈ CS E', D B (D' B W') = W') :
    IdentifiesDual B := by
  refine ⟨hc, fun f => ?_⟩
  obtain ⟨y, hy⟩ := exists_of_D'_D B h f
  refine ⟨y, hy, fun z hz => ?_⟩
  by_contra hne
  have h0 : z - y ≠ 0 := sub_ne_zero.2 hne
  have : mk (z - y) h0 ∈ D B (D' B ∅) := by
    rw [mk_mem_D]; intro m _; rw [map_sub, hz m, hy m, sub_self]
  rw [h' ∅ vide_mem_CS] at this
  exact this

/-- Under (b), Prop. 1 holds iff each space is the set of the continuous forms on the other. -/
theorem prop1_iff [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T1Space E]
    [TopologicalSpace E'] [IsTopologicalAddGroup E'] [ContinuousSMul ℝ E']
    [LocallyConvexSpace ℝ E'] [T1Space E'] (B : E →ₗ[ℝ] E' →ₗ[ℝ] ℝ)
    (h1 : ∀ m', Continuous fun m => B m m') (h2 : ∀ m, Continuous (B m)) :
    (BijOn (D B) (CS E) (CS E') ∧ InvOn (D' B) (D B) (CS E) (CS E')) ↔ HypD B := by
  refine ⟨fun h => ⟨identifiesDual_of_inv B h1 h.2.1 h.2.2, ?_⟩, prop1 B⟩
  refine identifiesDual_of_inv B.flip h2 (fun W hW => ?_) (fun W hW => ?_)
  · rw [D_flip_flip]; exact h.2.2 hW
  · rw [D_flip_flip]; exact h.2.1 hW

end Exact

/-! ### The example on `ℓ²` -/

/-- A real Hilbert space is semi-reflexive (Riesz). -/
theorem isSemiReflexive_hilbert {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : IsSemiReflexive H := by
  intro φ
  let e := InnerProductSpace.toDual ℝ H
  let ψ : StrongDual ℝ H :=
    { toFun := fun h => φ (e h)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun c x => by rw [map_smulₛₗ, map_smul]; rfl
      cont := φ.continuous.comp e.continuous }
  refine ⟨e.symm ψ, fun f => ?_⟩
  have h1 : φ f = ψ (e.symm f) := by simp [ψ]
  have h2 : f (e.symm ψ) = inner ℝ (e.symm f) (e.symm ψ) :=
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := e.symm ψ) (y := f)).symm
  have h3 : ψ (e.symm f) = inner ℝ (e.symm ψ) (e.symm f) :=
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := e.symm f) (y := ψ)).symm
  rw [h1, h2, h3, real_inner_comm]

/-- `ℓ²`, the real square-summable sequences. -/
noncomputable abbrev EllDeux := lp (fun _ : ℕ => ℝ) 2

private theorem norm_one_div_le_one (n : ℕ) : ‖(1 : ℝ) / (n + 1)‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

private theorem two_toReal_pos : 0 < (2 : ENNReal).toReal := by norm_num

/-- `T = diag(1/(n+1))` on `ℓ²`. -/
noncomputable def diagEllDeux : EllDeux →ₗ[ℝ] EllDeux where
  toFun x := ⟨fun n => 1 / ((n : ℝ) + 1) * x n, memℓp_gen (by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      ((memℓp_gen_iff two_toReal_pos).1 (lp.memℓp x))
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ two_toReal_pos.le
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_one_div_le_one n))⟩
  map_add' x y := by ext n; simp [mul_add]
  map_smul' c x := by ext n; simp [mul_left_comm]

/-- `z = (1/(n+1))`, not in the range of `T`. -/
noncomputable def suiteEllDeux : EllDeux := ⟨fun n => 1 / ((n : ℝ) + 1), memℓp_gen (by
  have h := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).2
    (Real.summable_one_div_nat_pow.2 one_lt_two)
  refine h.congr fun n => ?_
  rw [Real.norm_of_nonneg (by positivity)]
  norm_num)⟩

theorem diagEllDeux_apply (x : EllDeux) (n : ℕ) : diagEllDeux x n = 1 / ((n : ℝ) + 1) * x n := rfl

/-- The form `⟨x, y⟩ = (x | T y)`. -/
noncomputable def formeEllDeux : EllDeux →ₗ[ℝ] EllDeux →ₗ[ℝ] ℝ := (innerₗ EllDeux).compl₂ diagEllDeux

theorem formeEllDeux_apply (x y : EllDeux) : formeEllDeux x y = inner ℝ x (diagEllDeux y) := rfl

theorem formeEllDeux_symm (x y : EllDeux) : formeEllDeux x y = formeEllDeux y x := by
  rw [formeEllDeux_apply, formeEllDeux_apply, lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  simp only [diagEllDeux_apply, RCLike.inner_apply, conj_trivial]
  ring

theorem diagEllDeux_ne (y : EllDeux) : diagEllDeux y ≠ suiteEllDeux := by
  intro h
  have hy : ∀ n, y n = 1 := fun n => by
    have h1 : 1 / ((n : ℝ) + 1) * y n = 1 / ((n : ℝ) + 1) := congrArg (fun g : EllDeux => g n) h
    have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≠ 0 := by positivity
    exact mul_left_cancel₀ h2 (by rw [h1, mul_one])
  have := ((memℓp_gen_iff two_toReal_pos).1 (lp.memℓp y)).tendsto_atTop_zero
  simp only [hy, norm_one, Real.one_rpow] at this
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)

/-- On `ℓ²`: a separating, separately continuous form between two semi-reflexive spaces for which
Prop. 1 and Prop. 2 2° fail. -/
theorem prop1_fails_l2 :
    IsSemiReflexive EllDeux ∧
    (∀ y, Continuous fun x => formeEllDeux x y) ∧ (∀ x, Continuous (formeEllDeux x)) ∧
    (∀ x, (∀ y, formeEllDeux x y = 0) → x = 0) ∧ (∀ y, (∀ x, formeEllDeux x y = 0) → y = 0) ∧
    ¬ (BijOn (D formeEllDeux) (CS EllDeux) (CS EllDeux) ∧
      InvOn (D' formeEllDeux) (D formeEllDeux) (CS EllDeux) (CS EllDeux)) ∧
    ¬ ∀ W ∈ KS EllDeux, D' formeEllDeux (D formeEllDeux W) = closure W := by
  have h1 : ∀ y, Continuous fun x => formeEllDeux x y := fun y => by
    simp only [formeEllDeux_apply]; exact continuous_id.inner continuous_const
  have h2 : ∀ x, Continuous (formeEllDeux x) := fun x => by
    have : (fun y => formeEllDeux x y) = fun y => formeEllDeux y x :=
      funext fun y => formeEllDeux_symm x y
    show Continuous fun y => formeEllDeux x y
    rw [this]; exact h1 x
  have h4 : ∀ y, (∀ x, formeEllDeux x y = 0) → y = 0 := fun y h => by
    have h0 : diagEllDeux y = 0 := inner_self_eq_zero.1 (h (diagEllDeux y))
    ext n
    have h3 : 1 / ((n : ℝ) + 1) * y n = 0 := congrArg (fun g : EllDeux => g n) h0
    exact (mul_eq_zero.1 h3).resolve_left (by positivity)
  have key : ¬ ∀ W ∈ CS EllDeux, D' formeEllDeux (D formeEllDeux W) = W := fun h => by
    obtain ⟨y, hy⟩ := exists_of_D'_D formeEllDeux h (innerSL ℝ suiteEllDeux)
    refine diagEllDeux_ne y (ext_inner_left ℝ fun x => ?_)
    rw [← formeEllDeux_apply, hy x, innerSL_apply_apply, real_inner_comm]
  refine ⟨isSemiReflexive_hilbert, h1, h2,
    fun x h => h4 x fun y => by rw [formeEllDeux_symm, h y], h4, fun h => key h.2.1, fun h => key fun W hW => ?_⟩
  rw [h W hW.1, hW.2.closure_eq]

end Sphere

end Benzecri
