import Lorentz.FlrwFutureDivergence.Delay
import Lorentz.FlrwHyperbolicTifs
import Lorentz.TimelikeDiameter

/-!
# The distance diverges to the future along every inextendible timelike curve

Programme target T-loc-flrw-future-divergence (`programme/roadmap.toml`; layer 3, model `flrw`), part 2. **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, `:226–236` of
`references/sbierski/text/sbierski2023c.txt`, a text extraction, where the condition is quoted from another paper; the proof here is not the paper's.

* `TimeOrientation.IsPiecewiseTimelike.map_of_cones_at`: the image of a timelike curve by a map that keeps the cones at its points.
* `delay_facts`: the curve `(F(t), σ)` made from `γ = (t, σ)`, and its length.
* **`exists_forall_le_lorentzDist`**: any fibre: if `x ≪ γ(s₁)`, the points of `γ` with `t` large enough are at a distance at least `C` of `x`. The curves in the fibre are those of `γ`: no minimising geodesic is used, and no
  property of the fibre.
* `exists_lt_time_of_not_isFutureEnd`: for a complete fibre, `t` is not bounded along a future timelike curve without a future end point.
* **`flrw_tendsto_lorentzDist`**: `d(γ(r), γ(s)) → ∞` for every `r`, in the form of the hypothesis `hdist` of `not_extends_of_tendsto_lorentzDist` (`Lorentz.MinkowskiInextendible.General`).

## Hypothesis checklist

| hypothesis | here |
|---|---|
| fibre `S^d`, `ℝ^d` or `ℍ^d` | ⚠ weakened: any fibre with a closed embedding in a complete Euclidean space that is Lipschitz (`IsBoundedEmbedding`) |
| `a` of class C² | ⚠ weakened: continuous |
| `γ` future inextendible | ✓ no future end point; over `[-1, 0[`, any parameter |
| curves piecewise smooth | ✓ and piecewise of class C^k, `k ≠ 0` |
| a condition for `t → 0` | none |

## SCOPE (disclosed)

* The rate, `√(∫ a/√(1 + a²))` up to a constant, is not in the statement.
* That the condition on the integral is needed is not proved.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Function Filter MeasureTheory
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u u₁ v v₁ w

/-! ### A map along one curve -/

section Cones

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {E₁ : Type u₁} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {B : Type v₁} [TopologicalSpace B] [ChartedSpace E₁ B] [IsManifold 𝓘(ℝ, E₁) 1 B]
  {gN : Metric E N} {gB : Metric E₁ B} {τN : TimeOrientation gN} {τB : TimeOrientation gB} {ψ : N → B} {n : ℕ∞ω} {c : ℝ → N} {a b : ℝ}

/-- `TimeOrientation.IsPiecewiseTimelike.map_of_cones` for a map that is C^n, and keeps the future timelike cones, at the points of the curve only. -/
theorem TimeOrientation.IsPiecewiseTimelike.map_of_cones_at (hn : n ≠ 0) (hψ : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E₁) n ψ (c t))
    (hc : ∀ t ∈ Icc a b, ∀ v : TangentSpace 𝓘(ℝ, E) (c t), τN.IsFutureTimelike v → τB.IsFutureTimelike (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₁) ψ (c t) v)) (h : τN.IsPiecewiseTimelike n (Icc a b) c) :
    τB.IsPiecewiseTimelike n (Icc a b) (fun t ↦ ψ (c t)) := by
  have key : ∀ x y, x < y → Icc x y ⊆ Icc a b → τN.IsTimelikeSegment n c x y → τB.IsTimelikeSegment n (fun t ↦ ψ (c t)) x y := fun x y hxy hs h ↦ by
    refine ⟨fun t ht ↦ (hψ t (hs ht)).comp_contMDiffWithinAt t (h.1 t ht), fun t ht ↦ ?_⟩
    have h1 := ((h.1 t ht).mdifferentiableWithinAt hn).hasMFDerivWithinAt
    have h2 := ((hψ t (hs ht)).mdifferentiableAt hn).hasMFDerivAt.comp_hasMFDerivWithinAt t h1
    have h3 : (Metric.velocityOn (E := E₁) (fun t ↦ ψ (c t)) (Icc x y) t : E₁) = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₁) ψ (c t) (Metric.velocityOn (E := E) c (Icc x y) t) : E₁) := by
      refine Metric.velocityOn_of_hasMFDerivWithinAt (uniqueDiffOn_Icc hxy t ht) (h2.congr_mfderiv ?_)
      ext
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₁) ψ (c t) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c (Icc x y) t (1 : ℝ)) = (1 : ℝ) • _
      rw [one_smul]
      rfl
    exact (iff_of_eq (congrArg (fun q : E₁ ↦ τB.IsFutureTimelike (x := ψ (c t)) q) h3)).2 (hc t (hs ht) _ (h.2 t ht))
  exact ⟨h.1, fun t ht r hr hrt ↦ (h.left t ht r hr hrt).imp fun x hx ↦ ⟨hx.1, key x t hx.1.2 (Icc_subset_Icc (hr.1.trans hx.1.1) ht.2) hx.2⟩,
    fun t ht r hr hrt ↦ (h.right t ht r hr hrt).imp fun x hx ↦ ⟨hx.1, key t x hx.1.1 (Icc_subset_Icc ht.1 (hx.1.2.trans hr.2)) hx.2⟩⟩

end Cones

namespace WarpedProduct

variable {a : ℝ → ℝ} {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {F : Type v} [TopologicalSpace F] [ChartedSpace E' F] [IsManifold 𝓘(ℝ, E') 1 F]
  {n : ℕ∞ω} {h : ContMDiffRiemannianMetric 𝓘(ℝ, E') n E' (fun x : F ↦ TangentSpace 𝓘(ℝ, E') x)} {ha : ContinuousOn a posLine} {ha0 : ∀ t ∈ posLine, 0 < a t}

/-! ### The delayed curve -/

/-- The map `(t, q) ↦ (f(t), q)`. -/
def delay (f : ℝ → ℝ) (z : posLine × F) : posLine × F := (posTime f z.1, z.2)

omit [IsManifold 𝓘(ℝ, E') 1 F] in
theorem contMDiffAt_delay {k : ℕ∞ω} {f : ℝ → ℝ} {z : posLine × F} (h0 : 0 < f z.1) (hf : ContDiffAt ℝ k f z.1) : ContMDiffAt 𝓘(ℝ, ℝ × E') 𝓘(ℝ, ℝ × E') k (delay f) z := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) k (fun t : posLine ↦ posTime f t) z.1 := by
    refine contMDiffAt_opens_val_comp_iff.1 ?_
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) k (fun t : posLine ↦ f t) z.1 := (contMDiffAt_subtype_iff (U := posLine)).2 hf.contMDiffAt
    refine h2.congr_of_eventuallyEq ?_
    have h3 : ∀ᶠ t : posLine in 𝓝 z.1, 0 < f t := (hf.continuousAt.comp continuous_subtype_val.continuousAt).eventually (lt_mem_nhds h0)
    filter_upwards [h3] with t ht using coe_posTime ht
  have h2 := h1.comp z (contMDiff_fst (E := ℝ) (E' := E') (n := k) z)
  have h3 := contMDiff_snd (E := ℝ) (E' := E') (B := posLine) (F := F) (n := k) z
  rw [modelWithCornersSelf_prod] at h2 h3 ⊢
  exact h2.prodMk h3

omit [IsManifold 𝓘(ℝ, E') 1 F] in
theorem mfderiv_delay {f : ℝ → ℝ} {f' : ℝ} {z : posLine × F} (h0 : 0 < f z.1) (hf1 : ContDiffAt ℝ 1 f z.1) (hf : HasDerivAt f f' z.1) (v : ℝ × E') :
    (mfderiv 𝓘(ℝ, ℝ × E') 𝓘(ℝ, ℝ × E') (delay (F := F) f) z v : ℝ × E') = (f' * v.1, v.2) := by
  have hd := (contMDiffAt_delay (F := F) (E' := E') h0 hf1).mdifferentiableAt one_ne_zero
  have e1 := ((hasMFDerivAt_fst (E := ℝ) (E' := E') (delay f z)).comp z hd.hasMFDerivAt)
  have e2 := ((hasMFDerivAt_snd (E := ℝ) (E' := E') (delay f z)).comp z hd.hasMFDerivAt)
  refine Prod.ext ?_ ?_
  · -- the time
    have k0 : MDifferentiableAt 𝓘(ℝ, ℝ × E') 𝓘(ℝ, ℝ) (fun z : posLine × F ↦ posTime f z.1) z := e1.mdifferentiableAt
    have k1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : posLine → ℝ) z.1 _ := ((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (n := 1) (U := posLine)).mdifferentiable one_ne_zero z.1).hasMFDerivAt
    have k2 := (hf.hasFDerivAt.hasMFDerivAt.comp z.1 k1).comp z (hasMFDerivAt_fst (E := ℝ) (E' := E') z)
    have k3 : (fun z : posLine × F ↦ (posTime f z.1 : ℝ)) =ᶠ[𝓝 z] fun z ↦ f z.1 := by
      have h3 : ∀ᶠ z' : posLine × F in 𝓝 z, 0 < f z'.1 := (hf1.continuousAt.comp (f := fun z' : posLine × F ↦ (z'.1 : ℝ)) (by fun_prop)).eventually (lt_mem_nhds h0)
      filter_upwards [h3] with t ht using coe_posTime ht
    have k4 := (k2.congr_of_eventuallyEq k3).mfderiv
    have k5 : (mfderiv 𝓘(ℝ, ℝ × E') 𝓘(ℝ, ℝ) (fun z : posLine × F ↦ (posTime f z.1 : ℝ)) z v : ℝ) = f' * v.1 := by
      refine (congrArg (fun L : ℝ × E' →L[ℝ] ℝ ↦ L v) k4).trans ?_
      have key : ∀ s : ℝ, s = v.1 → s * f' = f' * v.1 := by rintro _ rfl; exact mul_comm _ _
      exact key _ (mfderiv_opens_val posLine z.1 v.1)
    exact (congrArg (fun L : ℝ × E' →L[ℝ] ℝ ↦ L v) e1.mfderiv).symm.trans ((mfderiv_opens_val_comp k0 v).symm.trans k5)
  · exact (congrArg (fun L : ℝ × E' →L[ℝ] E' ↦ L v) e2.mfderiv).symm.trans (congrArg (fun L : ℝ × E' →L[ℝ] E' ↦ L v) (hasMFDerivAt_snd (E := ℝ) (E' := E') z).mfderiv)

/-- **The length of a delayed curve.** `γ` is a future timelike curve over `[s₁, s₂]`; `f` and `G` are functions of the time as in `exists_delay`. The curve `(f(t), σ)` is timelike, and its length is at least `G(t(s₂)) - G(t(s₁))`. -/
theorem delay_facts {k : ℕ∞ω} (hk : k ≠ 0) {s₁ s₂ : ℝ} (hs : s₁ < s₂) {γ : ℝ → posLine × F} (hγ : (flrwTime posLine h ha ha0).IsPiecewiseTimelike k (Icc s₁ s₂) γ) {f f' G G' : ℝ → ℝ}
    (H : ∀ t ∈ Icc ((γ s₁).1 : ℝ) (γ s₂).1, 0 < f t ∧ ContDiffAt ℝ k f t ∧ HasDerivAt f (f' t) t ∧ HasDerivAt G (G' t) t ∧ 0 < f' t ∧ 0 ≤ G' t ∧ a (f t) ≤ f' t * a t ∧
      G' t ^ 2 * a t ^ 2 ≤ f' t ^ 2 * a t ^ 2 - a (f t) ^ 2) :
    (flrwTime posLine h ha ha0).IsPiecewiseTimelike k (Icc s₁ s₂) (fun s ↦ delay f (γ s)) ∧ G (γ s₂).1 - G (γ s₁).1 ≤ (flrwMetric posLine h ha ha0).lorentzLength (fun s ↦ delay f (γ s)) s₁ s₂ := by
  have i1 : s₁ ∈ Icc s₁ s₂ := left_mem_Icc.2 hs.le
  have i2 : s₂ ∈ Icc s₁ s₂ := right_mem_Icc.2 hs.le
  have hmono : ∀ x ∈ Icc s₁ s₂, ∀ y ∈ Icc s₁ s₂, x ≤ y → ((γ x).1 : ℝ) ≤ (γ y).1 := fun x hx y hy hxy ↦ by
    rcases hxy.eq_or_lt with rfl | hxy
    · exact le_rfl
    · exact (flrwTime_lt_of_lt (hγ.lt_of_lt hk (W := ⊤) (fun _ _ ↦ trivial) hx hy hxy)).le
  have hI : ∀ s ∈ Icc s₁ s₂, ((γ s).1 : ℝ) ∈ Icc ((γ s₁).1 : ℝ) (γ s₂).1 := fun s hs' ↦ ⟨hmono _ i1 _ hs' hs'.1, hmono _ hs' _ i2 hs'.2⟩
  have h1k : (1 : ℕ∞ω) ≤ k := ENat.one_le_iff_ne_zero_withTop.2 hk
  have hd : ∀ s ∈ Icc s₁ s₂, ∀ v : ℝ × E', (mfderiv 𝓘(ℝ, ℝ × E') 𝓘(ℝ, ℝ × E') (delay (F := F) f) (γ s) v : ℝ × E') = (f' (γ s).1 * v.1, v.2) := fun s hs' v ↦ by
    obtain ⟨k1, k2, k3, -⟩ := H _ (hI s hs')
    exact mfderiv_delay k1 (k2.of_le h1k) k3 v
  -- the form on the image of a timelike vector
  have hform : ∀ s ∈ Icc s₁ s₂, ∀ v : ℝ × E', (flrwTime posLine h ha ha0).IsFutureTimelike (x := γ s) v →
      0 < v.1 ∧ (G' (γ s).1 * v.1) ^ 2 ≤ (f' (γ s).1 * v.1) ^ 2 - a (f (γ s).1) ^ 2 * formAt h.inner (γ s).2 v.2 v.2 ∧ a (f (γ s).1) ^ 2 * formAt h.inner (γ s).2 v.2 v.2 < (f' (γ s).1 * v.1) ^ 2 := fun s hs' v hv ↦ by
    obtain ⟨k0, k1⟩ := flrwTime_isFutureTimelike_iff.1 hv
    obtain ⟨p0, -, -, -, p1, -, p3, p4⟩ := H _ (hI s hs')
    set t : ℝ := ((γ s).1 : ℝ)
    have at0 : 0 < a t := ha0 t (γ s).1.2
    have af0 : 0 < a (f t) := ha0 _ p0
    set S := formAt h.inner (γ s).2 v.2 v.2
    have q0 : 0 < a t ^ 2 := pow_pos at0 2
    -- `a(f)² S ≤ (a(f)²/a²) v₁²`
    have q1 : a (f t) ^ 2 * S * a t ^ 2 < a (f t) ^ 2 * v.1 ^ 2 := by have := mul_lt_mul_of_pos_left k1 (pow_pos af0 2); linarith
    have q2 := pow_le_pow_left₀ af0.le p3 2
    rw [mul_pow] at q2
    refine ⟨k0, ?_, ?_⟩
    · refine le_of_mul_le_mul_right ?_ q0
      have := mul_le_mul_of_nonneg_right p4 (sq_nonneg v.1)
      nlinarith
    · refine lt_of_mul_lt_mul_right ?_ q0.le
      have := mul_le_mul_of_nonneg_right q2 (sq_nonneg v.1)
      nlinarith
  have hcoe : ∀ s ∈ Icc s₁ s₂, ((delay f (γ s)).1 : ℝ) = f (γ s).1 := fun s hs' ↦ coe_posTime (H _ (hI s hs')).1
  have hc : (flrwTime posLine h ha ha0).IsPiecewiseTimelike k (Icc s₁ s₂) (fun s ↦ delay f (γ s)) := by
    refine hγ.map_of_cones_at hk (fun s hs' ↦ contMDiffAt_delay (H _ (hI s hs')).1 (H _ (hI s hs')).2.1) fun s hs' v hv ↦ ?_
    obtain ⟨k0, -, k2⟩ := hform s hs' v hv
    refine (iff_of_eq (congrArg (fun q : ℝ × E' ↦ (flrwTime posLine h ha ha0).IsFutureTimelike (x := delay f (γ s)) q) (hd s hs' v))).2 (flrwTime_isFutureTimelike_iff.2 ⟨mul_pos (H _ (hI s hs')).2.2.2.2.1 k0, ?_⟩)
    rw [hcoe s hs']; exact k2
  refine ⟨hc, ?_⟩
  obtain ⟨D, hD, hD1⟩ := hγ.isPiecewiseContMDiff.exists_finite hk hs
  have hcont : ContinuousOn (fun s ↦ G (γ s).1) (Icc s₁ s₂) := fun s hs' ↦
    (H _ (hI s hs')).2.2.2.1.continuousAt.comp_continuousWithinAt (f := fun s ↦ ((γ s).1 : ℝ)) ((continuous_subtype_val.comp continuous_fst).continuousAt.comp_continuousWithinAt (hγ.continuousOn hk s hs'))
  -- the right derivative of the time
  have hr : ∀ s ∈ Ioo s₁ s₂, ∃ v : ℝ × E', (flrwTime posLine h ha ha0).IsFutureTimelike (x := γ s) v ∧ HasDerivWithinAt (fun s ↦ ((γ s).1 : ℝ)) v.1 (Ioi s) s ∧
      (MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × E') γ s → (Metric.velocityOn (E := ℝ × E') γ univ s : ℝ × E') = v) := fun s hs' ↦ by
    obtain ⟨r, hr, h2⟩ := hγ.right s (Ioo_subset_Icc_self hs') s₂ i2 hs'.2
    have hsr : s ∈ Icc s r := left_mem_Icc.2 hr.1.le
    refine ⟨Metric.velocityOn (E := ℝ × E') γ (Icc s r) s, h2.2 s hsr, ?_, fun hm ↦ (Metric.velocityOn_subset (E := ℝ × E') (subset_univ (Icc s r)) hm.mdifferentiableWithinAt (uniqueDiffOn_Icc hr.1 s hsr)).symm⟩
    have k1 := ((h2.1 s hsr).mdifferentiableWithinAt hk).hasMFDerivWithinAt
    have k2 : HasMFDerivAt 𝓘(ℝ, ℝ × E') 𝓘(ℝ, ℝ) (fun z : posLine × F ↦ (z.1 : ℝ)) (γ s) _ :=
      ((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (n := 1) (U := posLine)).mdifferentiable one_ne_zero (γ s).1).hasMFDerivAt.comp (γ s) (hasMFDerivAt_fst (E := ℝ) (E' := E') (γ s))
    have k3 := k2.comp_hasMFDerivWithinAt s k1
    have k4 : HasFDerivWithinAt (fun s ↦ ((γ s).1 : ℝ)) (_ : ℝ →L[ℝ] ℝ) (Icc s r) s := k3.hasFDerivWithinAt
    refine (k4.hasDerivWithinAt.congr_deriv ?_).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hr.1)
    exact mfderiv_opens_val posLine (γ s).1 (Metric.velocityOn (E := ℝ × E') γ (Icc s r) s : ℝ × E').1
  choose! V hV1 hV2 hV3 using hr
  refine Metric.sub_le_lorentzLength (g := flrwMetric posLine h ha ha0) hk hs.le hc.isPiecewiseContMDiff (F := fun s ↦ G (γ s).1) (F' := fun s ↦ G' (γ s).1 * (V s).1) hcont
    (fun s hs' ↦ (H _ (hI s (Ioo_subset_Icc_self hs'))).2.2.2.1.comp_hasDerivWithinAt s (hV2 s hs')) hD.countable fun s hs' hsD ↦ ?_
  have hs'' := Ioo_subset_Icc_self hs'
  have hm := hD1 s hs' hsD
  obtain ⟨k0, k1, -⟩ := hform s hs'' _ (hV1 s hs')
  have k2 : (Metric.velocityOn (E := ℝ × E') (fun s ↦ delay f (γ s)) univ s : ℝ × E') = (f' (γ s).1 * (V s).1, (V s).2) := by
    have l1 := ((contMDiffAt_delay (F := F) (E' := E') (H _ (hI s hs'')).1 (H _ (hI s hs'')).2.1).mdifferentiableAt hk).hasMFDerivAt.comp_hasMFDerivWithinAt s (hm.mdifferentiableWithinAt (s := univ)).hasMFDerivWithinAt
    refine (Metric.velocityOn_of_hasMFDerivWithinAt (E := ℝ × E') (J := univ) uniqueDiffWithinAt_univ (w := mfderiv 𝓘(ℝ, ℝ × E') 𝓘(ℝ, ℝ × E') (delay f) (γ s) (Metric.velocityOn (E := ℝ × E') γ univ s)) (l1.congr_mfderiv ?_)).trans ?_
    · ext
      change mfderiv 𝓘(ℝ, ℝ × E') 𝓘(ℝ, ℝ × E') (delay f) (γ s) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × E') γ univ s (1 : ℝ)) = (1 : ℝ) • _
      rw [one_smul]; rfl
    · refine (hd s hs'' _).trans ?_
      rw [hV3 s hs' hm]
  rw [Metric.speedOn_of_velocityOn k2]
  have e : (flrwMetric posLine h ha ha0).val (delay f (γ s)) ((f' (γ s).1 * (V s).1, (V s).2) : ℝ × E') ((f' (γ s).1 * (V s).1, (V s).2) : ℝ × E') =
      -((f' (γ s).1 * (V s).1) * (f' (γ s).1 * (V s).1)) + a (delay f (γ s)).1 ^ 2 * formAt h.inner (γ s).2 (V s).2 (V s).2 := rfl
  rw [e, hcoe s hs'']
  refine Real.le_sqrt_of_sq_le (k1.trans (le_of_eq ?_))
  ring

/-! ### The distance -/

/-- **The distance to the points of a timelike curve along which `t → ∞`.** `a > 0` continuous on `]0, ∞[`, `∫^∞ a/√(1 + a²) = ∞`, any fibre `F`. If `x ≪ γ(s₁)`, then for every `C` there is a time after which the points of `γ`
are at a distance at least `C` of `x`. No property of `F` is used: the curve in `F` is that of `γ`. -/
theorem exists_forall_le_lorentzDist [IsManifold 𝓘(ℝ, E') ∞ F] (hD : Tendsto (fun T ↦ ∫ t in (1 : ℝ)..T, a t / √(1 + a t ^ 2)) atTop atTop) {k : ℕ∞} (hk : k ≠ 0) {s₁ : ℝ} {I : Set ℝ} {γ : ℝ → posLine × F}
    (hγ : (flrwTime posLine h ha ha0).IsPiecewiseTimelike k I γ) (hs₁ : s₁ ∈ I) {x : posLine × F} (hx : (flrwTime posLine h ha ha0).causality.lt ⊤ x (γ s₁)) (C : ℝ) :
    ∃ T : ℝ, ∀ s₂ ∈ I, s₁ < s₂ → T ≤ (γ s₂).1 → ENNReal.ofReal C ≤ (flrwTime posLine h ha ha0).lorentzDist k x (γ s₂) := by
  have hk' : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast hk
  haveI : IsManifold 𝓘(ℝ, E') k F := .of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have hJ : 0 < ((γ s₁).1 : ℝ) := (γ s₁).1.2
  -- `x ≪ (t₀, σ(s₁))` for a `t₀ < t(s₁)`
  obtain ⟨t₀, ht₀, ht₀1, hx'⟩ : ∃ t₀ : ℝ, ∃ h0 : 0 < t₀, t₀ < (γ s₁).1 ∧ (flrwTime posLine h ha ha0).causality.lt ⊤ x (⟨t₀, h0⟩, (γ s₁).2) := by
    have h1 : IsOpen {t : posLine | (flrwTime posLine h ha ha0).causality.lt ⊤ x (t, (γ s₁).2)} := ((flrwTime posLine h ha ha0).causality.isOpen_lt_right ⊤ x).preimage (by fun_prop)
    obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 h1 (γ s₁).1 hx
    have h3 : 0 < max ((γ s₁).1 / 2 : ℝ) ((γ s₁).1 - ε / 2) := lt_max_of_lt_left (half_pos hJ)
    refine ⟨_, h3, max_lt (half_lt_self hJ) (by linarith), h2 ?_⟩
    change |max ((γ s₁).1 / 2 : ℝ) ((γ s₁).1 - ε / 2) - (γ s₁).1| < ε
    rw [abs_lt]
    exact ⟨by linarith [le_max_right ((γ s₁).1 / 2 : ℝ) ((γ s₁).1 - ε / 2)], by linarith [max_lt (half_lt_self hJ) (by linarith : ((γ s₁).1 : ℝ) - ε / 2 < (γ s₁).1)]⟩
  obtain ⟨T, hT⟩ := exists_delay ha ha0 hD ht₀ ht₀1 C
  refine ⟨T, fun s₂ hs₂ h12 hT2 ↦ ?_⟩
  obtain ⟨-, f, f', G, G', e2, e1, hC, H⟩ := hT _ hT2
  have hγ' := hγ.mono (hγ.1.out hs₁ hs₂) ordConnected_Icc
  have hle : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  obtain ⟨h1, h2⟩ := delay_facts (f := f) (f' := f') (G := G) (G' := G') hk' h12 hγ' fun t ht ↦ by
    obtain ⟨p1, p2, p3⟩ := H t ht
    exact ⟨p1, p2.of_le hle, p3⟩
  have i1 : ((γ s₁).1 : ℝ) ∈ Icc ((γ s₁).1 : ℝ) (γ s₂).1 := ⟨le_rfl, (flrwTime_lt_of_lt (hγ.lt_of_lt hk' (W := ⊤) (fun _ _ ↦ trivial) hs₁ hs₂ h12)).le⟩
  have e3 : delay f (γ s₂) = γ s₂ := Prod.ext (Subtype.ext ((coe_posTime (by rw [e2]; exact (γ s₂).1.2)).trans e2)) rfl
  have h3 := TimeOrientation.ofReal_lorentzLength_le hk' h12 ((TimeOrientation.isFutureDirectedCurve_iff hk').2 ⟨⟨s₁, left_mem_Icc.2 h12.le, s₂, right_mem_Icc.2 h12.le, h12.ne⟩, h1⟩)
  rw [e3] at h3
  refine (ENNReal.ofReal_le_ofReal (hC.trans h2)).trans (h3.trans (TimeOrientation.lorentzDist_mono_left hk' ((TimeOrientation.curveLt_iff hk').2 ?_)))
  have h4 : ((delay f (γ s₁)).1 : ℝ) = f (γ s₁).1 := coe_posTime (H _ i1).1
  refine (flrwTime posLine h ha ha0).causality.lt_trans hx' (flrwTime_lt_slice (γ s₁).2 (by change t₀ < ((delay f (γ s₁)).1 : ℝ); rw [h4]; exact e1) (ordConnected_posLine.out ht₀ (delay f (γ s₁)).1.2))

/-! ### `t → ∞` along a curve without a future end point -/

section Complete

variable {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] {j : F → W} {K : ℝ}

/-- **Along a future timelike curve over `[-1, 0[` without a future end point, `t` is not bounded**, when the fibre is complete: `F` has a closed embedding in a Euclidean space that does not increase lengths by more than a factor. -/
theorem exists_lt_time_of_not_isFutureEnd (hj : IsBoundedEmbedding h j K) {k : ℕ∞ω} (hk : k ≠ 0) {γ : ℝ → posLine × F} (hγ : (flrwTime posLine h ha ha0).IsPiecewiseTimelike k (Ico (-1) 0) γ)
    (hend : ∀ x, ¬ IsFutureEnd (Ico (-1) 0) γ x) (T : ℝ) : ∃ s ∈ Ico (-1 : ℝ) 0, T < (γ s).1 := by
  by_contra hno
  push Not at hno
  have hT0 : 0 < T := lt_of_lt_of_le (γ (-1)).1.2 (hno (-1) (by norm_num))
  have hJ := ordConnected_posLine
  have hlt : ∀ s ∈ Ico (-1 : ℝ) 0, ∀ s' ∈ Ico (-1 : ℝ) 0, s ≤ s' → (flrwTime posLine h ha ha0).causality.le ⊤ (γ s) (γ s') := fun s hs s' hs' hss ↦ by
    rcases hss.eq_or_lt with rfl | hss
    · exact (flrwTime posLine h ha ha0).causality.le_refl trivial
    · exact (flrwTime posLine h ha ha0).causality.le_of_lt (hγ.lt_of_lt hk (W := ⊤) (fun _ _ ↦ trivial) hs hs' hss)
  have hmono : ∀ s ∈ Ico (-1 : ℝ) 0, ∀ s' ∈ Ico (-1 : ℝ) 0, s ≤ s' → ((γ s).1 : ℝ) ≤ (γ s').1 := fun s hs s' hs' hss ↦ by
    rcases flrwTime_eq_or_lt_of_le (hlt s hs s' hs' hss) with e | e
    · rw [e]
    · exact e.le
  let τ := flrwConformalTime a 1
  have hτ : ∀ s ∈ Ico (-1 : ℝ) 0, ∀ s' ∈ Ico (-1 : ℝ) 0, s ≤ s' → ‖j (γ s').2 - j (γ s).2‖ ≤ K * τ (γ s').1 - K * τ (γ s).1 := fun s hs s' hs' hss ↦ by
    have h1 := flrwTime_norm_sub_le hJ hj.contMDiff hj.pos hj.bound (hlt s hs s' hs' hss)
    rwa [← flrwConformalTime_sub hJ ha ha0 one_mem_posLine (γ s).1.2 (γ s').1.2, mul_sub] at h1
  have hτT : ∀ s ∈ Ico (-1 : ℝ) 0, τ (γ s).1 ≤ τ T := fun s hs ↦ by
    rcases (hno s hs).eq_or_lt with e | e
    · rw [← e]
    · have := flrwConformalTime_sub hJ ha ha0 one_mem_posLine (γ s).1.2 (show T ∈ posLine from hT0)
      have := flrwConformalTime_pos hJ ha ha0 (γ s).1.2 (show T ∈ posLine from hT0) e
      change flrwConformalTime a 1 _ ≤ flrwConformalTime a 1 _
      linarith
  have hneg : ∀ u ∈ Ioc (0 : ℝ) 1, -u ∈ Ico (-1 : ℝ) 0 := fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have m1 : (-1 : ℝ) ∈ Ico (-1 : ℝ) 0 := by norm_num
  have hK := hj.pos
  -- the limit in `W`
  set B := ‖j (γ (-1)).2‖ + 2 * K * τ T - K * τ (γ (-1)).1 + 1 with hB
  obtain ⟨P, hP, -⟩ := exists_limit_of_cone (V := W) (X := fun u ↦ (B - K * τ (γ (-u)).1, j (γ (-u)).2)) (fun u hu ↦ by
    have h1 := hτ (-1) m1 (-u) (hneg u hu) (hneg u hu).1
    have h2 : ‖j (γ (-u)).2‖ ≤ ‖j (γ (-1)).2‖ + ‖j (γ (-u)).2 - j (γ (-1)).2‖ := by simpa using norm_add_le (j (γ (-1)).2) (j (γ (-u)).2 - j (γ (-1)).2)
    have h3 := mul_le_mul_of_nonneg_left (hτT (-u) (hneg u hu)) hK.le
    change ‖j (γ (-u)).2‖ < B - K * τ (γ (-u)).1
    linarith) fun u hu u' hu' huu ↦ by
    have h1 := hτ (-u') (hneg u' hu') (-u) (hneg u hu) (by linarith)
    change ‖j (γ (-u')).2 - j (γ (-u)).2‖ ≤ (B - K * τ (γ (-u')).1) - (B - K * τ (γ (-u)).1)
    rw [norm_sub_rev]; linarith
  have hrev : Tendsto (fun s : ℝ ↦ -s) (𝓝[<] 0) (𝓝[>] 0) := by simpa using tendsto_neg_nhdsLT (a := (0 : ℝ))
  have hW : Tendsto (fun s ↦ j (γ s).2) (𝓝[<] 0) (𝓝 P.2) := by
    refine (((continuous_snd.tendsto P).comp hP).comp hrev).congr fun s ↦ ?_
    simp only [comp_apply, neg_neg]
  have hmem : ∀ᶠ s in 𝓝[<] (0 : ℝ), s ∈ Ico (-1 : ℝ) 0 := Ico_mem_nhdsLT (by norm_num)
  obtain ⟨q, hq⟩ : P.2 ∈ range j := hj.isClosedEmbedding.isClosed_range.mem_of_tendsto hW (.of_forall fun s ↦ ⟨_, rfl⟩)
  have hσ : Tendsto (fun s ↦ (γ s).2) (𝓝[<] 0) (𝓝 q) := by
    rw [hj.isClosedEmbedding.isInducing.tendsto_nhds_iff, hq]; exact hW
  -- the limit of the time
  have ht := MonotoneOn.tendsto_nhdsWithin_Ioo_left (f := fun s ↦ ((γ s).1 : ℝ)) (y := (-1 : ℝ)) (x := 0) (by simp) (fun s hs s' hs' ↦ hmono s ⟨hs.1.le, hs.2⟩ s' ⟨hs'.1.le, hs'.2⟩)
    ⟨T, by rintro _ ⟨s, hs, rfl⟩; exact hno s ⟨hs.1.le, hs.2⟩⟩
  set tm := sSup ((fun s ↦ ((γ s).1 : ℝ)) '' Ioo (-1) 0)
  have ht0 : 0 < tm := lt_of_lt_of_le (γ (-1)).1.2 (ge_of_tendsto ht (by filter_upwards [hmem] with s hs using hmono (-1) m1 s hs hs.1))
  have hlim : Tendsto γ (𝓝[<] 0) (𝓝 (⟨tm, ht0⟩, q)) := (tendsto_subtype_rng.2 ht).prodMk_nhds hσ
  refine hend (⟨tm, ht0⟩, q) fun O hO ↦ ?_
  obtain ⟨l, hl, h1⟩ := mem_nhdsLT_iff_exists_Ico_subset.1 (hlim hO)
  exact ⟨max l (-1), ⟨le_max_right _ _, max_lt hl (by norm_num)⟩, fun s hs hs' ↦ h1 ⟨(le_max_left _ _).trans hs', hs.2⟩⟩

/-- **The distance diverges along every future inextendible timelike curve.** `a > 0` continuous on `]0, ∞[`, with `∫^∞ a/√(1 + a²) dt = ∞`; the fibre is complete (`IsBoundedEmbedding`). For a future timelike curve `γ` over `[-1, 0[` without a
future end point and every `r`, `d(γ(r), γ(s)) → ∞` for `s → 0`: the hypothesis of `not_extends_of_tendsto_lorentzDist`. No condition for `t → 0`. -/
theorem flrw_tendsto_lorentzDist [IsManifold 𝓘(ℝ, E') ∞ F] (hj : IsBoundedEmbedding h j K) (hD : Tendsto (fun T ↦ ∫ t in (1 : ℝ)..T, a t / √(1 + a t ^ 2)) atTop atTop) {k : ℕ∞} (hk : k ≠ 0) {γ : ℝ → posLine × F}
    (hγ : (flrwTime posLine h ha ha0).IsPiecewiseTimelike k (Ico (-1) 0) γ) (hend : ∀ x, ¬ IsFutureEnd (Ico (-1) 0) γ x) :
    ∀ r ∈ Ico (-1 : ℝ) 0, Tendsto (fun s ↦ (flrwTime posLine h ha ha0).lorentzDist k (γ r) (γ s)) (𝓝[<] 0) (𝓝 ⊤) := fun r hr ↦ by
  have hk' : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast hk
  have h1 : r / 2 ∈ Ico (-1 : ℝ) 0 := ⟨by linarith [hr.1, hr.2], by linarith [hr.2]⟩
  refine ENNReal.tendsto_nhds_top fun N ↦ ?_
  obtain ⟨T, hT⟩ := exists_forall_le_lorentzDist hD hk hγ h1 (hγ.lt_of_lt hk' (W := ⊤) (fun _ _ ↦ trivial) hr h1 (by linarith [hr.2])) (N + 1)
  obtain ⟨s₀, hs₀, hs₀T⟩ := exists_lt_time_of_not_isFutureEnd hj hk' hγ hend T
  filter_upwards [Ioo_mem_nhdsLT (max_lt h1.2 hs₀.2)] with s hs
  have hs1 : s ∈ Ico (-1 : ℝ) 0 := ⟨h1.1.trans ((le_max_left _ _).trans hs.1.le), hs.2⟩
  have h2 := flrwTime_lt_of_lt (hγ.lt_of_lt hk' (W := ⊤) (fun _ _ ↦ trivial) hs₀ hs1 ((le_max_right _ _).trans_lt hs.1))
  refine lt_of_lt_of_le ?_ (hT s hs1 ((le_max_left _ _).trans_lt hs.1) (hs₀T.le.trans h2.le))
  rw [ENNReal.lt_ofReal_iff_toReal_lt (by simp)]
  simp

end Complete

end WarpedProduct

end Lorentz
