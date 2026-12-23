import Lorentz.ExtendIsometry.MaximalGeodesic

/-!
# Null geodesics, and the corner of a broken causal geodesic

Target T-lor-null-geodesics (`programme/roadmap.toml`; layer 3), part 1. No label is marked.

* `TimeOrientation.IsFutureNull`, `TimeOrientation.IsNullGeodesicOn`: null future-directed vectors; geodesics
  whose velocity is one at every time. `Metric.IsGeodesicOn.isNullGeodesicOn`: one time is enough.
* `Metric.exists_smul_eq_of_val_nonneg`: two causal future-directed vectors with `0 ≤ g(p, q)` are
  positively proportional. So `g(p, q) < 0` as soon as they are not.
* `Metric.IsConvexNormal.exists_smul_of_not_lt`: **the corner in a convex set `V`**. If `x ≤_V z ≤_V y` and not
  `x ≪_V y`, with `z` different from `x` and `y`, the geodesics from `x` to `z` and from `z` to `y` have positively
  proportional velocities at `z`.
  `Metric.IsConvexNormal.exists_eq_exp_of_not_lt`: so `z` is on the geodesic from `x` to `y`.
* `TimeOrientation.lt_of_corner`: **a broken causal geodesic of `U` with a genuine corner gives `≪_U`**, null
  pieces included.

**Proof of the corner.** Let `Q(r) = g(w x r, w x r)`, with `w x r` the initial velocity of the geodesic from `x`
to `r`. By the Gauss lemma `dQ_z(q) = 2 g(p, q)`, with `p` the velocity at `z` of the geodesic from `x`. If
`g(p, q) < 0`, `Q < 0` just after `z` on the geodesic of initial velocity `q`: these points are in the
chronological future of `x`, and push-up concludes. No second variation is used.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `g` of class C², `M` of class C³, Hausdorff | ✓ carried |
| `E` finite-dimensional | ✓ carried (`≤_V` of a convex set, push-up) |
| `M` connected, second countable | ⚠ weakened: not used |

## SCOPE (disclosed)

* The pieces are parametrised by `[0, 1]`; `Metric.IsGeodesicOn.comp_affine` gives the others.
* The converse of `lt_of_corner` is false and not claimed: an unbroken null geodesic may join points in the
  relation `≪`, for example beyond a conjugate point.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

/-! ### Null vectors and null geodesics -/

namespace TimeOrientation

variable {g : Metric E M} (τ : TimeOrientation g)

/-- `v` is a **null future-directed vector**: nonzero, `g(v, v) = 0`, in the future cone. -/
def IsFutureNull {x : M} (v : TangentSpace 𝓘(ℝ, E) x) : Prop :=
  τ.IsFutureCausal v ∧ g.val x v v = 0

/-- `γ` is a **null geodesic**, future-directed, on `J`: a geodesic with a null future-directed velocity at
every time. -/
def IsNullGeodesicOn (γ : ℝ → M) (J : Set ℝ) : Prop :=
  g.IsGeodesicOn γ J ∧ ∀ t ∈ J, τ.IsFutureNull (Metric.velocityOn (E := E) γ J t)

variable {τ}

theorem isFutureNull_congr {p q : TangentBundle 𝓘(ℝ, E) M} (h : p = q) :
    τ.IsFutureNull p.2 ↔ τ.IsFutureNull q.2 := by rw [h]

theorem IsFutureNull.smul {x : M} {v : TangentSpace 𝓘(ℝ, E) x} (h : τ.IsFutureNull v) {k : ℝ}
    (hk : 0 < k) : τ.IsFutureNull (k • v) := by
  refine ⟨h.1.smul hk, ?_⟩
  simp only [map_smul, smul_apply, smul_eq_mul, h.2, mul_zero]

/-- A causal future-directed vector that is not timelike is null. -/
theorem IsFutureCausal.isFutureNull {x : M} {v : TangentSpace 𝓘(ℝ, E) x} (h : τ.IsFutureCausal v)
    (hn : ¬ τ.IsFutureTimelike v) : τ.IsFutureNull v :=
  ⟨h, le_antisymm h.1.2 (not_lt.1 fun h1 ↦ hn ⟨h1, h.2⟩)⟩

end TimeOrientation

namespace Metric

variable {g : Metric E M} {τ : TimeOrientation g}

/-- **A geodesic on an interval is null and future-directed as soon as it is at one time.** -/
theorem IsGeodesicOn.isNullGeodesicOn [g.IsStrong] [IsManifold 𝓘(ℝ, E) 2 M] (hg : g.IsCkMetric 1)
    {γ : ℝ → M} {J : Set ℝ} (h : g.IsGeodesicOn γ J) (hJ : J.OrdConnected) {s : ℝ} (hs : s ∈ J)
    (h0 : τ.IsFutureNull (velocityOn (E := E) γ J s)) : τ.IsNullGeodesicOn γ J :=
  ⟨h, fun _ ht ↦ ⟨h.isFutureCausal hg hJ hs ht h0.1, (h.val_velocityOn_eq hg hJ ht hs).trans h0.2⟩⟩

/-- **Two causal future-directed vectors with `0 ≤ g(p, q)` are positively proportional**, and then null. -/
theorem exists_smul_eq_of_val_nonneg {x : M} {p q : TangentSpace 𝓘(ℝ, E) x} (hp : τ.IsFutureCausal p)
    (hq : τ.IsFutureCausal q) (h : 0 ≤ g.val x p q) : ∃ l : ℝ, 0 < l ∧ q = l • p := by
  set a := g.val x (τ.field x) p with ha
  set b := g.val x (τ.field x) q with hb
  have ha0 : a < 0 := hp.2
  have hb0 : b < 0 := hq.2
  have h1 : g.val x (τ.field x) (b • p - a • q) = 0 := by
    simp only [map_sub, map_smul, smul_eq_mul, ← ha, ← hb]; ring
  have h2 : g.val x (b • p - a • q) (b • p - a • q) ≤ 0 := by
    have h3 : g.val x (b • p - a • q) (b • p - a • q) =
        b ^ 2 * g.val x p p - 2 * (a * b) * g.val x p q + a ^ 2 * g.val x q q := by
      simp only [map_sub, map_smul, sub_apply, smul_apply,
        smul_eq_mul, g.symm x q p]
      ring
    rw [h3]
    have h4 := mul_nonneg (sq_nonneg b) (neg_nonneg.2 hp.1.2)
    have h5 := mul_nonneg (sq_nonneg a) (neg_nonneg.2 hq.1.2)
    have h6 := mul_nonneg (mul_pos_of_neg_of_neg ha0 hb0).le h
    linarith
  have h3 : b • p - a • q = 0 := by
    by_contra h4
    exact absurd ((τ.timelike x).pos_of_orthogonal h1 h4) (not_lt.2 h2)
  refine ⟨b / a, div_pos_of_neg_of_neg hb0 ha0, ?_⟩
  have h4 : a • q = b • p := (sub_eq_zero.1 h3).symm
  rw [div_eq_inv_mul, mul_smul, ← h4, smul_smul, inv_mul_cancel₀ ha0.ne, one_smul]

section Strong

variable [g.IsStrong] [T2Space M] [IsManifold 𝓘(ℝ, E) 3 M]

/-- A geodesic on an interval is given by `exp` at any of its points. -/
theorem IsGeodesicOn.exp_sub_smul (hg : g.IsCkMetric 2) {γ : ℝ → M} {J : Set ℝ} (h : g.IsGeodesicOn γ J)
    (hJ : J.OrdConnected) (hJu : UniqueDiffOn ℝ J) {a t : ℝ} (ha : a ∈ J) (ht : t ∈ J) :
    (⟨γ a, (t - a) • velocityOn γ J a⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain ∧
      g.exp ⟨γ a, (t - a) • velocityOn γ J a⟩ = γ t := by
  have h1 := h.comp_affine 1 a
  have hpre : (fun s : ℝ ↦ 1 * s + a) ⁻¹' J = (fun s ↦ s + a) ⁻¹' J := by simp
  have hoc : ((fun s : ℝ ↦ 1 * s + a) ⁻¹' J).OrdConnected := by
    rw [hpre]; exact hJ.preimage_mono fun _ _ h ↦ by gcongr
  have h0 : (0 : ℝ) ∈ (fun s : ℝ ↦ 1 * s + a) ⁻¹' J := by simpa using ha
  have htm : t - a ∈ (fun s : ℝ ↦ 1 * s + a) ⁻¹' J := by simpa using ht
  rcases subsingleton_or_uniqueDiffOn hoc with hs | hu
  · obtain rfl : a = t := by
      have := hs h0 htm
      linarith
    have h2 : (⟨γ a, (a - a) • velocityOn γ J a⟩ : TangentBundle 𝓘(ℝ, E) M) = ⟨γ a, 0⟩ := by
      rw [sub_self, zero_smul]
    rw [h2]
    exact exp_zero hg _
  have h2 := h1.exp_smul hg hoc hu h0 htm
  have h3 := velocityOn_comp_affine h hJu 1 a (s := 0) h0 (hu 0 h0)
  have h4 : (⟨γ (1 * 0 + a), (t - a) • velocityOn (fun s ↦ γ (1 * s + a)) ((fun s ↦ 1 * s + a) ⁻¹' J) 0⟩ :
      TangentBundle 𝓘(ℝ, E) M) = ⟨γ a, (t - a) • velocityOn γ J a⟩ := by
    refine (tangentBundle_mk_eq (E := E) rfl (congrArg (fun x : E ↦ (t - a) • x) h3)).trans ?_
    have key : ∀ q : ℝ, q = a → (⟨γ q, (t - a) • ((1 : ℝ) • velocityOn γ J q)⟩ :
        TangentBundle 𝓘(ℝ, E) M) = ⟨γ a, (t - a) • velocityOn γ J a⟩ := by rintro q rfl; rw [one_smul]
    exact key _ (by ring)
  rw [h4] at h2
  refine ⟨h2.1, h2.2.trans (congrArg γ (by ring))⟩

/-- **Two pieces with proportional velocities make one geodesic**: if `exp_z` is defined at `-p` and at `l p`,
`l > 0`, then `s ↦ exp_z (((1 + l) s - 1) p)` is a geodesic over `[0, 1]`, at `z` at the time `1 / (1 + l)`, with
the velocity `(1 + l) p`. -/
theorem isGeodesicOn_exp_join (hg : g.IsCkMetric 2) {z : M} {p : TangentSpace 𝓘(ℝ, E) z} {l : ℝ}
    (hl : 0 < l) (h1 : (⟨z, (-1 : ℝ) • p⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain)
    (h2 : (⟨z, l • p⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain) :
    g.IsGeodesicOn (fun s : ℝ ↦ g.exp ⟨z, ((1 + l) * s + -1) • p⟩) (Icc 0 1) ∧
      (⟨g.exp ⟨z, ((1 + l) * (1 + l)⁻¹ + -1) • p⟩,
        velocityOn (fun s : ℝ ↦ g.exp ⟨z, ((1 + l) * s + -1) • p⟩) (Icc 0 1) (1 + l)⁻¹⟩ :
          TangentBundle 𝓘(ℝ, E) M) = ⟨z, (1 + l) • p⟩ := by
  obtain ⟨hDo, hc, hc0⟩ := isGeodesicOn_geodesicTimes hg (x := z) (v := p)
  have hD := isOpen_geodesicTimes hg (x := z) (v := p)
  have hl1 : 0 < 1 + l := by linarith
  have h3 := hc.comp_affine (1 + l) (-1)
  have hopen : IsOpen ((fun s : ℝ ↦ (1 + l) * s + -1) ⁻¹' g.geodesicTimes z p) := hD.preimage (by fun_prop)
  have hsub : Icc (0 : ℝ) 1 ⊆ (fun s : ℝ ↦ (1 + l) * s + -1) ⁻¹' g.geodesicTimes z p := fun s hs ↦
    hDo.out (x := -1) h1 (y := l) h2 ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  refine ⟨h3.mono hsub, ?_⟩
  have hm : (1 + l)⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨(inv_pos.2 hl1).le, inv_le_one_of_one_le₀ (by linarith)⟩
  have h4 := h3.velocityOn_mono hopen.uniqueDiffOn hsub hm (uniqueDiffOn_Icc_zero_one _ hm)
  have h5 := velocityOn_comp_affine hc hD.uniqueDiffOn (1 + l) (-1) (hsub hm) (hopen.uniqueDiffOn _ (hsub hm))
  refine (tangentBundle_mk_eq (E := E) rfl (h4.trans h5)).trans ?_
  have key : ∀ r : ℝ, r = 0 → (⟨g.exp ⟨z, r • p⟩, (1 + l) • velocityOn (fun t : ℝ ↦ g.exp ⟨z, t • p⟩)
      (g.geodesicTimes z p) r⟩ : TangentBundle 𝓘(ℝ, E) M) = ⟨z, (1 + l) • p⟩ := by
    rintro r rfl
    obtain ⟨h6, h7⟩ := TotalSpace.mk.inj hc0
    exact tangentBundle_mk_eq (E := E) h6 (congrArg (fun x : E ↦ (1 + l) • x) (eq_of_heq h7))
  exact key _ (by rw [mul_inv_cancel₀ hl1.ne']; ring)

end Strong

/-- The velocity towards a point of a geodesic: along a geodesic `γ` that stays in the convex set `V` between
the times `a` and `t`, `w (γ a) (γ t) = (t - a) γ'(a)`. -/
theorem IsConvexNormal.eq_sub_smul_velocityOn [g.IsStrong] [T2Space M] [IsManifold 𝓘(ℝ, E) 3 M] {m : ℕ∞ω}
    {V : Set M} {w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x} (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    {γ : ℝ → M} {J : Set ℝ} (hγ : g.IsGeodesicOn γ J) (hJ : J.OrdConnected) (hJu : UniqueDiffOn ℝ J) {a t : ℝ}
    (ha : a ∈ J) (ht : t ∈ J) (hV : ∀ s ∈ uIcc a t, γ s ∈ V) :
    w (γ a) (γ t) = (t - a) • velocityOn (E := E) γ J a := by
  obtain ⟨h1, h2⟩ := hγ.exp_sub_smul hg hJ hJu ha ht
  set v : TangentSpace 𝓘(ℝ, E) (γ a) := velocityOn (E := E) γ J a with hv
  obtain ⟨-, h3, h4⟩ := isGeodesicOn_exp_smul hg h1
  have h5 : ∀ u ∈ Icc (0 : ℝ) 1, a + u * (t - a) ∈ uIcc a t := fun u hu ↦ by
    rcases le_total a t with hat | hat
    · exact mem_uIcc.2 (.inl ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩)
    · exact mem_uIcc.2 (.inr ⟨by nlinarith [hu.2], by nlinarith [hu.1]⟩)
  have h6 : ∀ u ∈ Icc (0 : ℝ) 1, g.exp ⟨γ a, u • (t - a) • v⟩ = γ (a + u * (t - a)) := fun u hu ↦ by
    have h7 := (hγ.exp_sub_smul hg hJ hJu ha (hJ.uIcc_subset ha ht (h5 u hu))).2
    rwa [add_sub_cancel_left, mul_smul] at h7
  have h7 := h.velocity_eq _ h3 fun u hu ↦ by
    rw [h6 u hu]; exact hV _ (h5 u hu)
  rw [h7] at h4
  have key : ∀ r s : M, r = γ a → s = γ t → (⟨r, w r s⟩ : TangentBundle 𝓘(ℝ, E) M) = ⟨γ a, w (γ a) (γ t)⟩ := by
    rintro r s rfl rfl; rfl
  rw [key _ _ (by rw [zero_smul]; exact (exp_zero hg _).2) (by rw [one_smul]; exact h2)] at h4
  exact eq_of_heq (TotalSpace.mk.inj h4).2

/-! ### The corner in a convex set -/

section Finite

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ, E) 3 M]
  {m : ℕ∞ω} {V : Opens M} {w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x} {x y z : M}

omit [T2Space M] in
/-- Push-up of a C² metric, in relational form. -/
theorem IsCkMetric.pushUp_iff (hg : g.IsCkMetric 2) (τ : TimeOrientation g) (U : Opens M) {x y z : M} :
    (τ.causality.lt U x y → τ.causality.le U y z → τ.causality.lt U x z) ∧
      (τ.causality.le U x y → τ.causality.lt U y z → τ.causality.lt U x z) := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  exact Causal.Causality.pushUp_iff.1 (hg.causality_pushUp (τ := τ) (by norm_num)).2.1 U (x := x) (y := y) (z := z)

/-- **The corner in a convex set**: for `x ≤_V z ≤_V y`, `z` different from both, if not `x ≪_V y`, then the
velocity at `z` towards `y` is a positive multiple of the one with which the geodesic from `x` arrives. -/
theorem IsConvexNormal.exists_smul_of_not_lt (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hxz : τ.causality.le V x z) (hzy : τ.causality.le V z y) (hx : x ≠ z) (hy : y ≠ z)
    (hn : ¬ τ.causality.lt V x y) : ∃ l : ℝ, 0 < l ∧ w z y = l • (-w z x) := by
  have hxV : x ∈ V := τ.causality.le_mem_left hxz
  have hzV : z ∈ V := τ.causality.le_mem_right hxz
  have hyV : y ∈ V := τ.causality.le_mem_right hzy
  have hp : τ.IsFutureCausal (-w z x) := ((h.le_iff_past hm hg hzV hxV).1 hxz).resolve_left hx
  have hq : τ.IsFutureCausal (w z y) := ((h.le_iff hm hg hzV hyV).1 hzy).resolve_left hy
  refine exists_smul_eq_of_val_nonneg hp hq (not_lt.1 fun hneg ↦ hn ?_)
  obtain ⟨Φ, hN, hVΦ, -, hsymm⟩ := h.exists_isNormalNbhd hm hxV
  -- the radial vector at `z` is the velocity of the geodesic from `x`
  have hrad : (g.radial x Φ z : E) = -w z x := by
    obtain ⟨h1, h2, h3⟩ := h.isGeodesicOn hg hxV hzV
    have h4 := h.velocityOn_one h1 (h.exp_smul_mem x hxV z hzV)
    have h5 := hN.radial_eq_velocityOn hg (hVΦ hzV)
    rw [hsymm z hzV] at h5
    have h6 : (⟨g.exp ⟨x, (1 : ℝ) • w x z⟩, velocityOn (fun t : ℝ ↦ g.exp ⟨x, t • w x z⟩) (Icc 0 1) 1⟩ :
        TangentBundle 𝓘(ℝ, E) M) = ⟨z, -w z x⟩ := by
      rw [h4]
      have key : ∀ r s : M, r = z → s = x → (⟨r, -w r s⟩ : TangentBundle 𝓘(ℝ, E) M) = ⟨z, -w z x⟩ := by
        rintro r s rfl rfl; rfl
      exact key _ _ h3 h2
    exact eq_of_heq (TotalSpace.mk.inj (h5.trans h6)).2
  have harc := h.isArc_of_le hm hg hzy hy
  set γ : ℝ → M := fun t ↦ g.exp ⟨z, t • w z y⟩ with hγ
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hγ0 : γ 0 = z := harc.source
  -- the derivative of `Q` along `γ` at `z`
  have hder := hasDerivWithinAt_comp_of_isArc harc h01
    (hN.hasMFDerivAt_radialSq hg (hVΦ (harc.mem 0 h01)))
  have hval : ((2 : ℝ) • g.val (γ 0) (g.radial x Φ (γ 0))) (velocity (E := E) γ 0) =
      2 * g.val z (-w z x) (w z y) := by
    have h1 := (isGeodesicOn_exp_smul hg (h.exp_eq z hzV y hyV).1).2.2
    have h2 := congrArg (fun P : TangentBundle 𝓘(ℝ, E) M ↦ (2 : ℝ) * g.val P.1 (g.radial x Φ P.1) P.2) h1
    refine Eq.trans ?_ (h2.trans ?_)
    · rfl
    · exact congrArg (fun a : E ↦ (2 : ℝ) * g.form z a (w z y)) hrad
  have hder' : HasDerivWithinAt (fun s ↦ g.radialSq x Φ (γ s)) (2 * g.val z (-w z x) (w z y))
      (Icc 0 1) 0 := hval ▸ hder
  have hQ0 : g.radialSq x Φ (γ 0) ≤ 0 := by
    rw [hγ0, ← hN.val_radial hg (hVΦ hzV)]
    exact (congrArg (fun a : E ↦ g.form z a a) hrad).trans_le hp.1.2
  -- so `Q < 0` at some later time
  obtain ⟨s, hs, hs0, hQs⟩ : ∃ s ∈ Icc (0 : ℝ) 1, 0 < s ∧ g.radialSq x Φ (γ s) < 0 := by
    have h1 := (hasDerivWithinAt_iff_tendsto_slope.1 hder').eventually_lt_const
      (show 2 * g.val z (-w z x) (w z y) < 0 by linarith)
    have h2 : (Icc (0 : ℝ) 1 \ {0}) = Ioc 0 1 := Icc_sdiff_left
    rw [h2, nhdsWithin_Ioc_eq_nhdsGT zero_lt_one] at h1
    obtain ⟨s, h3, h4⟩ := (h1.and (Ioc_mem_nhdsGT zero_lt_one)).exists
    refine ⟨s, ⟨h4.1.le, h4.2⟩, h4.1, ?_⟩
    rw [slope_def_field, sub_zero, div_neg_iff] at h3
    rcases h3 with h3 | h3
    · exact absurd h3.2 (not_lt.2 h4.1.le)
    · linarith [h3.1]
  have hcurve : τ.causality.CausalCurveOn V γ 0 1 := harc.causalCurveOn
  have hγs : γ s ∈ V := harc.mem s hs
  have h1 : τ.causality.le V x (γ s) :=
    τ.causality.le_trans hxz (hγ0 ▸ hcurve.le_of_le le_rfl hs.1 hs.2)
  have h2 : g.val x (w x (γ s)) (w x (γ s)) < 0 := by
    have h3 : g.radialSq x Φ (γ s) = g.form x (w x (γ s)) (w x (γ s)) := by
      rw [radialSq, hsymm _ hγs]
    exact h3 ▸ hQs
  have h3 : τ.causality.lt V x (γ s) := by
    refine (h.lt_iff hm hg hxV hγs).2 ⟨h2, ?_⟩
    rcases (h.le_iff hm hg hxV hγs).1 h1 with h4 | h4
    · rw [h4, h.self hxV] at h2
      simp at h2
    · exact h4.2
  have h4 : τ.causality.le V (γ s) y := harc.target ▸ hcurve.le_of_le hs.1 hs.2 le_rfl
  exact (hg.pushUp_iff τ V).1 h3 h4

/-- **If `x ≤_V z ≤_V y` and not `x ≪_V y`, then `z` is on the geodesic of `V` from `x` to `y`.** -/
theorem IsConvexNormal.exists_eq_exp_of_not_lt (hm : m ≠ 0) (h : g.IsConvexNormal m V w)
    (hg : g.IsCkMetric 2) (hxz : τ.causality.le V x z) (hzy : τ.causality.le V z y)
    (hn : ¬ τ.causality.lt V x y) : ∃ s ∈ Icc (0 : ℝ) 1, z = g.exp ⟨x, s • w x y⟩ := by
  have hxV : x ∈ V := τ.causality.le_mem_left hxz
  have hzV : z ∈ V := τ.causality.le_mem_right hxz
  have hyV : y ∈ V := τ.causality.le_mem_right hzy
  obtain ⟨-, e0, e1⟩ := h.isGeodesicOn hg hxV hyV
  rcases eq_or_ne x z with rfl | hx
  · exact ⟨0, by simp, e0.symm⟩
  rcases eq_or_ne y z with rfl | hy
  · exact ⟨1, by simp, e1.symm⟩
  obtain ⟨l, hl, hlw⟩ := h.exists_smul_of_not_lt hm hg hxz hzy hx hy hn
  have hl1 : 0 < 1 + l := by linarith
  set p := -w z x with hpdef
  have hp1 : ∀ r : ℝ, r • w z x = (-r) • p := fun r ↦ by rw [hpdef, smul_neg, neg_smul, neg_neg]
  have hq1 : ∀ r : ℝ, r • w z y = (r * l) • p := fun r ↦ by rw [hlw, smul_smul]
  have a1 : (⟨z, (-1 : ℝ) • p⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain := by
    have := (h.exp_eq z hzV x hxV).1
    rwa [← one_smul ℝ (w z x), hp1] at this
  have a2 : (⟨z, l • p⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain := by
    rw [← hlw]; exact (h.exp_eq z hzV y hyV).1
  obtain ⟨hγ, -⟩ := isGeodesicOn_exp_join hg hl a1 a2
  set γ : ℝ → M := fun s ↦ g.exp ⟨z, ((1 + l) * s + -1) • p⟩ with hγdef
  have hγV : MapsTo γ (Icc 0 1) V := fun s hs ↦ by
    rcases le_total ((1 + l) * s + -1) 0 with h1 | h1
    · have h2 := h.exp_smul_mem z hzV x hxV (-((1 + l) * s + -1)) ⟨by linarith, by nlinarith [hs.1]⟩
      rwa [hp1, neg_neg] at h2
    · have h2 := h.exp_smul_mem z hzV y hyV (((1 + l) * s + -1) / l)
        ⟨div_nonneg h1 hl.le, (div_le_one hl).2 (by nlinarith [hs.2])⟩
      rwa [hq1, div_mul_cancel₀ _ hl.ne'] at h2
  have b0 : γ 0 = x := by
    have h1 := (h.exp_eq z hzV x hxV).2
    rw [← one_smul ℝ (w z x), hp1] at h1
    simpa [hγdef] using h1
  have b1 : γ 1 = y := by
    have h1 := (h.exp_eq z hzV y hyV).2
    rw [hlw] at h1
    simpa [hγdef] using h1
  have hs : (1 + l)⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨(inv_pos.2 hl1).le, inv_le_one_of_one_le₀ (by linarith)⟩
  have h2 := h.eq_exp hg hγ hγV hs
  rw [b0, b1] at h2
  refine ⟨_, hs, h2 ▸ ?_⟩
  have h3 : ((1 + l) * (1 + l)⁻¹ + -1) = 0 := by rw [mul_inv_cancel₀ hl1.ne']; ring
  simp only [hγdef, h3, zero_smul]
  exact (exp_zero hg z).2.symm

end Finite

end Metric

/-! ### The corner on the manifold -/

namespace TimeOrientation

variable {g : Metric E M} {τ : TimeOrientation g} [FiniteDimensional ℝ E] [T2Space M]
  [IsManifold 𝓘(ℝ, E) 3 M]

/-- **A broken causal geodesic with a genuine corner gives `≪`**: `γ₁` and `γ₂` are geodesics of the open set
`U` over `[0, 1]`, `γ₁` ends where `γ₂` begins, their velocities there are causal and future-directed (null, for
instance), and the second is not a positive multiple of the first. Then `γ₁(0) ≪_U γ₂(1)`. -/
theorem lt_of_corner (hg : g.IsCkMetric 2) {U : Opens M} {γ₁ γ₂ : ℝ → M}
    (h₁ : g.IsGeodesicOn γ₁ (Icc 0 1)) (h₂ : g.IsGeodesicOn γ₂ (Icc 0 1))
    (hU₁ : MapsTo γ₁ (Icc 0 1) U) (hU₂ : MapsTo γ₂ (Icc 0 1) U) (hz : γ₁ 1 = γ₂ 0)
    (hp : τ.IsFutureCausal (Metric.velocityOn (E := E) γ₁ (Icc 0 1) 1))
    (hq : τ.IsFutureCausal (Metric.velocityOn (E := E) γ₂ (Icc 0 1) 0))
    (hne : ∀ l : ℝ, 0 < l → (⟨γ₂ 0, Metric.velocityOn γ₂ (Icc 0 1) 0⟩ : TangentBundle 𝓘(ℝ, E) M) ≠
      ⟨γ₁ 1, l • Metric.velocityOn γ₁ (Icc 0 1) 1⟩) : τ.causality.lt U (γ₁ 0) (γ₂ 1) := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  have hg1 : g.IsCkMetric 1 := hg.of_le (by norm_num)
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hoc : (Icc (0 : ℝ) 1).OrdConnected := ordConnected_Icc
  have hu := uniqueDiffOn_Icc_zero_one
  -- the two pieces are causal arcs of `U`
  have arc₁ : IsArc (fun v ↦ τ.IsFutureCausal v) U γ₁ (γ₁ 0) (γ₁ 1) :=
    ⟨(h₁.contMDiffOn hg1 hu).of_le (by norm_num), hU₁,
      fun t ht ↦ h₁.isFutureCausal hg1 hoc h1m ht hp, rfl, rfl⟩
  have arc₂ : IsArc (fun v ↦ τ.IsFutureCausal v) U γ₂ (γ₂ 0) (γ₂ 1) :=
    ⟨(h₂.contMDiffOn hg1 hu).of_le (by norm_num), hU₂,
      fun t ht ↦ h₂.isFutureCausal hg1 hoc h0m ht hq, rfl, rfl⟩
  have cur₁ : τ.causality.CausalCurveOn U γ₁ 0 1 := arc₁.causalCurveOn
  have cur₂ : τ.causality.CausalCurveOn U γ₂ 0 1 := arc₂.causalCurveOn
  -- a convex neighbourhood of the corner
  obtain ⟨V, hVU, hzV, -, w, hw⟩ := Metric.exists_isConvexNormal (m := 1) one_ne_zero (n := 2) (k := 3)
    (by norm_num) (by norm_num) hg (x₀ := γ₁ 1) (U.isOpen.mem_nhds (hU₁ h1m))
  let V₀ : Opens M := ⟨V, hw.isOpen⟩
  have hw₀ : g.IsConvexNormal ((1 : ℕ∞) : ℕ∞ω) (V₀ : Set M) w := hw
  have hVU₀ : V₀ ≤ U := hVU
  by_contra hn
  -- two times, one on each piece
  obtain ⟨a, ha0, ha1, ha⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ s ∈ Icc (0 : ℝ) 1, 1 - a ≤ s → γ₁ s ∈ V := by
    obtain ⟨ε, hε, h1⟩ := _root_.Metric.mem_nhdsWithin_iff.1
      (h₁.continuousOn 1 h1m (hw.isOpen.mem_nhds hzV))
    refine ⟨min (ε / 2) 1, lt_min (by linarith) one_pos, min_le_right _ _, fun s hs h2 ↦ h1 ⟨?_, hs⟩⟩
    rw [_root_.Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [min_le_left (ε / 2) 1], by linarith [hs.2]⟩
  obtain ⟨b, hb0, hb1, hb⟩ : ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∀ s ∈ Icc (0 : ℝ) 1, s ≤ b → γ₂ s ∈ V := by
    obtain ⟨ε, hε, h1⟩ := _root_.Metric.mem_nhdsWithin_iff.1
      (h₂.continuousOn 0 h0m (hw.isOpen.mem_nhds (hz ▸ hzV)))
    refine ⟨min (ε / 2) 1, lt_min (by linarith) one_pos, min_le_right _ _, fun s hs h2 ↦ h1 ⟨?_, hs⟩⟩
    rw [_root_.Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [min_le_left (ε / 2) 1]⟩
  have ham : 1 - a ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hbm : b ∈ Icc (0 : ℝ) 1 := ⟨hb0.le, hb1⟩
  have hxV : γ₁ (1 - a) ∈ V := ha _ ham le_rfl
  have hyV : γ₂ b ∈ V := hb _ hbm le_rfl
  have hcV₁ : τ.causality.CausalCurveOn V₀ γ₁ (1 - a) 1 :=
    Causal.CurveOn.restrict cur₁ ham.1 le_rfl hVU₀ fun s hs ↦ ha s ⟨ham.1.trans hs.1, hs.2⟩ hs.1
  have hcV₂ : τ.causality.CausalCurveOn V₀ γ₂ 0 b :=
    Causal.CurveOn.restrict cur₂ le_rfl hb1 hVU₀ fun s hs ↦ hb s ⟨hs.1, hs.2.trans hb1⟩ hs.2
  have hxz : τ.causality.le V₀ (γ₁ (1 - a)) (γ₁ 1) := hcV₁.le_of_le le_rfl ham.2 le_rfl
  have hzy : τ.causality.le V₀ (γ₁ 1) (γ₂ b) := hz ▸ hcV₂.le_of_le le_rfl hb0.le le_rfl
  have hn' : ¬ τ.causality.lt V₀ (γ₁ (1 - a)) (γ₂ b) := fun h1 ↦ hn <| by
    have h2 := (hg.pushUp_iff τ U).2 (cur₁.le_of_le le_rfl ham.1 ham.2) (τ.causality.lt_mono hVU₀ h1)
    exact (hg.pushUp_iff τ U).1 h2 (cur₂.le_of_le hbm.1 hbm.2 le_rfl)
  -- the velocities towards the two points
  set p : E := Metric.velocityOn (E := E) γ₁ (Icc 0 1) 1 with hpdef
  set q : E := Metric.velocityOn (E := E) γ₂ (Icc 0 1) 0 with hqdef
  have hp0 : p ≠ 0 := hp.1.1
  have hq0 : q ≠ 0 := hq.1.1
  have hwx : (w (γ₁ 1) (γ₁ (1 - a)) : E) = (-a) • p := by
    have h1 := hw.eq_sub_smul_velocityOn hg h₁ hoc hu h1m ham fun s hs ↦ by
      rw [uIcc_of_ge ham.2] at hs
      exact ha s ⟨ham.1.trans hs.1, hs.2⟩ hs.1
    rwa [show 1 - a - 1 = -a by ring] at h1
  have hwy : (w (γ₁ 1) (γ₂ b) : E) = b • q := by
    have h1 := hw.eq_sub_smul_velocityOn hg h₂ hoc hu h0m hbm fun s hs ↦ by
      rw [uIcc_of_le hb0.le] at hs
      exact hb s ⟨hs.1, hs.2.trans hb1⟩ hs.2
    rw [sub_zero] at h1
    have key : ∀ r : M, r = γ₂ 0 → (w r (γ₂ b) : E) = w (γ₂ 0) (γ₂ b) := by rintro r rfl; rfl
    exact (key _ hz).trans h1
  have hself : (w (γ₁ 1) (γ₁ 1) : E) = 0 := hw.self hzV
  have hx : γ₁ (1 - a) ≠ γ₁ 1 := fun h1 ↦ by
    rw [h1, hself] at hwx
    exact smul_ne_zero (neg_ne_zero.2 ha0.ne') hp0 hwx.symm
  have hy : γ₂ b ≠ γ₁ 1 := fun h1 ↦ by
    rw [h1, hself] at hwy
    exact smul_ne_zero hb0.ne' hq0 hwy.symm
  obtain ⟨l, hl, h3⟩ := hw₀.exists_smul_of_not_lt (by simp) hg hxz hzy hx hy hn'
  have h4 : b • q = l • (-((-a) • p)) := hwy.symm.trans (h3.trans (congrArg (fun c : E ↦ l • (-c)) hwx))
  refine hne (b⁻¹ * (l * a)) (by positivity) (tangentBundle_mk_eq (E := E) hz.symm ?_)
  change q = (b⁻¹ * (l * a)) • p
  rw [mul_smul, mul_smul, show l • a • p = b • q by rw [h4, neg_smul, neg_neg], smul_smul, inv_mul_cancel₀ hb0.ne', one_smul]

end TimeOrientation

end Lorentz
