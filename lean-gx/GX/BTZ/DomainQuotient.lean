import GX.BTZ.HolInjective
import Causal.Flat.Cla.CoverMax

/-!
# The quotient of the domain of dependence of an invariant surface: `Γ∖D(S)`, globally hyperbolic, with Cauchy surface `Γ∖S`

Target `T-btz-surj-domain-quotient` (`roadmap/roadmap.toml`; plan:
`lean-gx/campaign/T-btz-headline-repr/PLAN.md` § 2, step 3). A step towards the surjectivity of
`papers/btz/legacy/labeled/BTZ_1.tex` § 4.2, l.1181–1250 (`btzprop:surjective`), which is not proved
here. It takes the place, on the regular part, of the sentence of the text

> we can check $M$ is globally hyperbolic by showing that $t$ is a Cauchy-time function (l.1203)

for the surface `S = {κx + f(x)}` of the plan instead of the polyhedra of the text.

* **The statement**, `GX.DomainQuotient.quotient_dependenceDomain`, in `𝐌ⁿ`, any `n`. Let `S` be
  entire, acausal and null-saturated, `Γ`-invariant, with `Γ` free and proper on `S`
  (`Causal.Flat.CCAction Γ S`). Then the domain of dependence `D(S)` is open and convex, `Γ∖D(S)`
  is a flat spacetime, globally hyperbolic, and `Γ∖S` is an acausal Cauchy surface of it. No
  loxodromic element is asked. This holds for each model `B` of the quotient (`IsQuotientOf B Γ`)
  and each projection `π : D(S) → B` (`IsQuotProj Γ π`), not for one constructed `B` only.
* **The domain** `D(S)`, `domOpens S`. `mem_domOpens_iff`: `z ∈ D(S)` if and only if for each null `(1, u)`
  there are points of `S` strictly on both sides of the null hyperplane `z + (1, u)^⊥`. So `D(S)`
  is open (`isOpen_dependenceDomain`) and convex (`convex_dependenceDomain`), and `J⁺(D(S)) ⊆ D(S)`
  if and only if each `⟨(1, u) | ·⟩` is unbounded below on `S`
  (`Jplus_subset_dependenceDomain_iff`, `Jplus_subset_dependenceDomain`).
* **The order of `B`**: `le_iff` (`π p ≤ π q` if and only if `p ≤ γq` in `𝐌ⁿ` for some `γ ∈ Γ`),
  `exists_le_lift`, `Jplus_eq`.
* **The surface**: `isCauchySurface_surface`, `isAcausal_surface`, `preimage_surface` (its lift is
  `S`), `isClosed_surface`, `isConnected_surface`, `isOpenQuotientMap_surface` (it is the quotient
  space `Γ∖S`), `isCompact_image` (a part `A` of it is compact when `A ⊆ ΓK`, `K ⊆ A` compact).
* **Dimension three**: `isSpacelikeLipschitz_surface`, `exists_devPair` (the holonomy; `π₁(B) ≅ Γ`,
  the developed image is `D(S)`), `flatE0_package` (`B` as an `𝔼₀`-manifold with no singular line).

## The proof

`D(S)` is the set of the points all of whose causal lines meet `S`. For a null line, by
null-saturation, this is a condition on `⟨(1, u) | z⟩` alone: to be a value taken on `S`. The values
are an interval, `S` being connected, open since `S` is the graph of a strict contraction; the null
directions are compact. The rest is in lean-causal, inside the proof of
`Causal.Flat.Cla.cover_range_eq_of_mgh`: `γx − x` is space-like on `D(S)`, `Γ` is proper there, and
two points are related through finitely many `γ`. `Causal.Flat.Lox.bcor_loxo_proper_both`, which the
plan proposed, is not used: it is about the larger `Ω(S)` and asks a loxodromic element.

## Hypothesis checklist

| the title | here |
|---|---|
| `S` entire, acausal, null-saturated | ✓ carried, `Causal.Flat.CCPrime S`. Entire: `S` meets each time-like line; acausal: for `≤` of `𝐌ⁿ` |
| `Γ` free and proper on `S` | ✓ carried, with « `Γ` keeps `S` », in `Causal.Flat.CCAction Γ S`; `Γ` a subgroup of `Isom₀(𝐌ⁿ)`, not only of its linear part |
| the interior of the domain of dependence | ✓ carried; the interior is the whole domain (`coe_domOpens`) |
| a loxodromic element (the plan) | ⚠ weakened: not asked |
| dimension three | ⚠ weakened: § 1, § 2 in every dimension |
| « globally hyperbolic » | causal, with compact diamonds; a Cauchy surface is a set met once by each inextendible causal curve, as in the strict library |

## Instances

* `exists_level_four`: `S = ℋ ⊆ 𝐌³`, `Γ` the image of the subgroup of level 4 of `SL₂(ℤ)`
  (`Causal.Flat.gamma4 0`), all the hypotheses at once, `Γ ≠ 1`; `D(S) = I⁺(0)`
  (`domOpens_hyperboloid`), and the null heights are unbounded below
  (`exists_minkB_lt_hyperboloid`). By hand: `Γ` has index 24 in `PSL₂(ℤ)`, and `Γ∖ℋ` is a
  sphere less six points, each a cusp, so not compact.
* `domOpens_ne_omegaSOpens`: `D(S) ≠ Ω(S)` can occur, for `Γ = 1`; always `D(S) ⊆ Ω(S)`
  (`domOpens_le_omegaSOpens`).

## SCOPE (disclosed)

* (a) No surface `S` is built for a holonomy with a translation part: that is
  `T-btz-surj-kappa-surface` and `T-btz-surj-potential`. The instance is linear.
* (b) `Γ∖S` is shown space-like in the Lipschitz sense only. That it is smooth when `S` is, in the
  sense of `GX.CuspCauchy.IsSmoothCauchySurface`, is not here: it is for `T-btz-surj-fill-cauchy`,
  from `compiled_probe` of `lean-gx/campaign/T-btz-surj-domain-quotient/AUDIT-1.json`.
* (c) `Γ∖D(S)` is not shown to be Cauchy-maximal, nor to be Cauchy-complete.
* (d) « Null-saturated » is not shown to be necessary.
* (e) `exists_devPair` gives some projection `π`; the results of § 2 hold for it, as for any other.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal as pinned
in `lake-manifest.json`.
-/

namespace GX

open Set Function TopologicalSpace Filter Topology
open Causal.Flat
open scoped Pointwise

namespace DomainQuotient

universe u v

variable {d : ℕ}

/-! ## § 1 The domain of dependence of `S`, by null hyperplanes -/

section Domain

variable {S : Set (Causal.Minkowski d)}

/-- `D(S)`, as an open set: the interior of the domain of dependence of `S` in `𝐌ⁿ`. For `S` with
(CC′) the interior is not needed (`coe_domOpens`). -/
def domOpens (S : Set (Causal.Minkowski d)) : Opens (Causal.Minkowski d) :=
  ⟨interior ((Causal.minkowski d).dependenceDomain ⊤ S), isOpen_interior⟩

/-- A non-zero null vector is a multiple of a `(1, u)`, `|u| = 1`. -/
theorem exists_eq_smul_nullVec {ℓ : Causal.Minkowski d} (h0 : ℓ ≠ 0) (hℓ : Causal.Flat.minkQ ℓ = 0) :
    ∃ (c : ℝ) (u : PenroseSphere d), c ≠ 0 ∧ ℓ = c • nullVec u := by
  have h1 : ℓ.1 ≠ 0 := fun h => h0 (eq_zero_of_fst_eq_zero h hℓ.le)
  have h2 : ‖ℓ.2‖ = |ℓ.1| := by
    rw [← abs_of_nonneg (norm_nonneg ℓ.2), ← sq_eq_sq_iff_abs_eq_abs]
    have := hℓ
    simp only [Causal.Flat.minkQ] at this
    linarith
  refine ⟨ℓ.1, ⟨ℓ.1⁻¹ • ℓ.2, ?_⟩, h1, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs, h2,
      inv_mul_cancel₀ (abs_ne_zero.2 h1)]
  · refine Prod.ext ?_ ?_
    · simp [nullVec]
    · simp [nullVec, smul_smul, mul_inv_cancel₀ h1]

/-- Through each point of an entire acausal `S` the null height `⟨(1,u) | ·⟩` takes on `S` a smaller
and a larger value. -/
theorem exists_minkB_lt_lt (hS : IsEntireAcausalGraph S) {q : Causal.Minkowski d} (hq : q ∈ S)
    (u : PenroseSphere d) : (∃ s ∈ S, minkB (nullVec u) s < minkB (nullVec u) q) ∧
      ∃ s ∈ S, minkB (nullVec u) q < minkB (nullVec u) s := by
  obtain ⟨f, hf, rfl⟩ := isEntireAcausalGraph_iff.1 hS
  have hu : ‖(u : EuclideanSpace ℝ (Fin d))‖ = 1 := norm_penroseSphere u
  have hu0 : (u : EuclideanSpace ℝ (Fin d)) ≠ 0 := fun h => by rw [h, norm_zero] at hu; norm_num at hu
  have hq' : q.1 = f q.2 := hq
  have huu : inner ℝ (u : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hu]; norm_num
  refine ⟨⟨(f (q.2 - u), q.2 - u), rfl, ?_⟩, ⟨(f (q.2 + u), q.2 + u), rfl, ?_⟩⟩
  · have h := hf (q.2 - u) q.2 (by simpa using hu0)
    rw [sub_sub_cancel_left, norm_neg, hu] at h
    rw [minkB_nullVec, minkB_nullVec, inner_sub_right, huu, hq']
    linarith [(abs_lt.1 h).1]
  · have h := hf (q.2 + u) q.2 (by simpa using hu0)
    rw [add_sub_cancel_left, hu] at h
    rw [minkB_nullVec, minkB_nullVec, inner_add_right, huu, hq']
    linarith [(abs_lt.1 h).2]

/-- **The domain of dependence by its null hyperplanes**: for `S` with (CC′), `z` is in the domain of
dependence of `S` if and only if, for each null direction `(1, u)`, `S` has a point strictly on each
side of the null hyperplane of direction `(1, u)` through `z`. -/
theorem mem_dependenceDomain_iff (hS : CCPrime S) {z : Causal.Minkowski d} :
    z ∈ (Causal.minkowski d).dependenceDomain ⊤ S ↔ ∀ u : PenroseSphere d,
      (∃ s ∈ S, minkB (nullVec u) s < minkB (nullVec u) z) ∧
        ∃ s ∈ S, minkB (nullVec u) z < minkB (nullVec u) s := by
  constructor
  · intro hz u
    obtain ⟨s, hs⟩ := exists_mem_nullLine_of_mem_dependenceDomain hz (nullVec_ne_zero u)
      (minkQ_nullVec u)
    have h : minkB (nullVec u) (z + s • nullVec u) = minkB (nullVec u) z := by
      rw [minkB_nullVec, minkB_nullVec]
      simp only [nullVec, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_penroseSphere]
      ring
    have := exists_minkB_lt_lt hS.entire hs u
    rwa [h] at this
  · intro h
    obtain ⟨f, hf, rfl⟩ := isEntireAcausalGraph_iff.1 hS.entire
    refine mem_dependenceDomain_of_meets hf fun v hv hv0 => ?_
    rcases hv.2.lt_or_eq with hvt | hvn
    · refine hS.entire.meets z v ⟨?_, hvt⟩
      exact lt_of_le_of_ne hv.1 fun h1 => hv0 (eq_zero_of_fst_eq_zero h1.symm hv.2)
    · obtain ⟨c, u, hc, rfl⟩ := exists_eq_smul_nullVec hv0 hvn
      obtain ⟨⟨s, hs, h1⟩, s', hs', h2⟩ := h u
      obtain ⟨q, hq, hqz⟩ := (isPreconnected_graph f hf.lipschitzWith.continuous).intermediate_value
        hs hs' (continuous_minkB_nullVec u).continuousOn ⟨h1.le, h2.le⟩
      refine hS.nullSat z _ hv0 hvn ⟨q, hq, ?_⟩ z (by simp [minkB])
      have h3 : minkB (nullVec u) (q - z) = 0 := by
        simp only [minkB_nullVec] at hqz ⊢
        simp only [Prod.fst_sub, Prod.snd_sub, inner_sub_right]
        linarith
      rw [minkB_comm]
      have h4 : minkB (c • nullVec u) (q - z) = c * minkB (nullVec u) (q - z) := by
        simp only [minkB, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_left]; ring
      rw [h4, h3, mul_zero]

/-- **The domain of dependence is open**, for `S` with (CC′): the null directions are a compact
sphere. -/
theorem isOpen_dependenceDomain (hS : CCPrime S) :
    IsOpen ((Causal.minkowski d).dependenceDomain ⊤ S) := by
  have hc : Continuous fun w : Causal.Minkowski d × PenroseSphere d => minkB (nullVec w.2) w.1 := by
    simp only [minkB_nullVec]; fun_prop
  have hc' : ∀ s : Causal.Minkowski d,
      Continuous fun w : Causal.Minkowski d × PenroseSphere d => minkB (nullVec w.2) s := fun s => by
    simp only [minkB_nullVec]; fun_prop
  set O : Set (Causal.Minkowski d × PenroseSphere d) :=
    (⋃ s ∈ S, {w | minkB (nullVec w.2) s < minkB (nullVec w.2) w.1}) ∩
      ⋃ s ∈ S, {w | minkB (nullVec w.2) w.1 < minkB (nullVec w.2) s} with hO
  have hOo : IsOpen O := (isOpen_biUnion fun s _ => isOpen_lt (hc' s) hc).inter
    (isOpen_biUnion fun s _ => isOpen_lt hc (hc' s))
  have he : (Causal.minkowski d).dependenceDomain ⊤ S = (Prod.fst '' Oᶜ)ᶜ := by
    ext z
    rw [mem_dependenceDomain_iff hS]
    simp only [hO, mem_compl_iff, mem_image, Prod.exists, exists_and_right, exists_eq_right,
      not_exists, not_not, mem_inter_iff, mem_iUnion, mem_setOf_eq, exists_prop]
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ hOo.isClosed_compl).isOpen_compl

/-- For `S` with (CC′), `D(S)` is the whole domain of dependence. -/
theorem coe_domOpens (hS : CCPrime S) :
    (domOpens S : Set (Causal.Minkowski d)) = (Causal.minkowski d).dependenceDomain ⊤ S :=
  (isOpen_dependenceDomain hS).interior_eq

/-- Membership in `D(S)`. -/
theorem mem_domOpens_iff (hS : CCPrime S) {z : Causal.Minkowski d} :
    z ∈ domOpens S ↔ ∀ u : PenroseSphere d,
      (∃ s ∈ S, minkB (nullVec u) s < minkB (nullVec u) z) ∧
        ∃ s ∈ S, minkB (nullVec u) z < minkB (nullVec u) s := by
  rw [← mem_dependenceDomain_iff hS, ← coe_domOpens hS]; rfl

/-- `S ⊆ D(S)`. -/
theorem subset_domOpens (hS : IsEntireAcausalGraph S) : S ⊆ domOpens S := by
  obtain ⟨f, hf, rfl⟩ := isEntireAcausalGraph_iff.1 hS
  exact graph_subset_interior_dependenceDomain hf

/-- **The domain of dependence is convex**: it is an intersection of slabs between two parallel null
hyperplanes, possibly at infinity. -/
theorem convex_dependenceDomain (hS : CCPrime S) :
    Convex ℝ ((Causal.minkowski d).dependenceDomain ⊤ S) := by
  intro x hx y hy a b ha hb hab
  rw [mem_dependenceDomain_iff hS] at hx hy ⊢
  intro u
  have h : minkB (nullVec u) (a • x + b • y) =
      a * minkB (nullVec u) x + b * minkB (nullVec u) y := by
    simp only [minkB_nullVec, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      inner_add_right, real_inner_smul_right]
    ring
  have hle : min (minkB (nullVec u) x) (minkB (nullVec u) y) ≤ minkB (nullVec u) (a • x + b • y) := by
    rw [h]
    calc _ = a * min (minkB (nullVec u) x) (minkB (nullVec u) y) +
          b * min (minkB (nullVec u) x) (minkB (nullVec u) y) := by rw [← add_mul, hab, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
  have hge : minkB (nullVec u) (a • x + b • y) ≤ max (minkB (nullVec u) x) (minkB (nullVec u) y) := by
    rw [h]
    calc _ ≤ a * max (minkB (nullVec u) x) (minkB (nullVec u) y) +
          b * max (minkB (nullVec u) x) (minkB (nullVec u) y) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      _ = _ := by rw [← add_mul, hab, one_mul]
  constructor
  · rcases min_choice (minkB (nullVec u) x) (minkB (nullVec u) y) with e | e <;> rw [e] at hle
    · obtain ⟨s, hs, h1⟩ := (hx u).1; exact ⟨s, hs, h1.trans_le hle⟩
    · obtain ⟨s, hs, h1⟩ := (hy u).1; exact ⟨s, hs, h1.trans_le hle⟩
  · rcases max_choice (minkB (nullVec u) x) (minkB (nullVec u) y) with e | e <;> rw [e] at hge
    · obtain ⟨s, hs, h1⟩ := (hx u).2; exact ⟨s, hs, hge.trans_lt h1⟩
    · obtain ⟨s, hs, h1⟩ := (hy u).2; exact ⟨s, hs, hge.trans_lt h1⟩

/-- `D(S)` is convex. -/
theorem convex_domOpens (hS : CCPrime S) : Convex ℝ (domOpens S : Set (Causal.Minkowski d)) := by
  rw [coe_domOpens hS]; exact convex_dependenceDomain hS

/-- `D(S)` is causally convex in `𝐌ⁿ`. -/
theorem causallyConvexIn_domOpens (hS : IsEntireAcausalGraph S) :
    (Causal.minkowski d).CausallyConvexIn (domOpens S : Set (Causal.Minkowski d)) ⊤ := by
  obtain ⟨f, hf, rfl⟩ := isEntireAcausalGraph_iff.1 hS
  exact Cla.cover_causallyConvexIn hf

/-- `S` is a Cauchy surface of `D(S)`. -/
theorem isCauchySurfaceOn_domOpens (hS : IsEntireAcausalGraph S) :
    (Causal.minkowski d).IsCauchySurfaceOn (domOpens S) S := by
  obtain ⟨f, hf, rfl⟩ := isEntireAcausalGraph_iff.1 hS
  exact isCauchySurfaceOn_interior_dependenceDomain hf

/-- `D(S)` is globally hyperbolic, as a flat spacetime. -/
theorem globallyHyperbolic_domOpens (hS : IsEntireAcausalGraph S) :
    (flatCausality d (domOpens S)).GloballyHyperbolic :=
  globallyHyperbolic_subtype _
    (globallyHyperbolicOn_of_causallyConvexIn (causallyConvexIn_domOpens hS))

/-- The causal order of `D(S)` is that of `𝐌ⁿ`. -/
theorem le_domOpens_iff (hS : CCPrime S) (p q : domOpens S) :
    (flatCausality d (domOpens S)).le ⊤ p q ↔
      (Causal.minkowski d).le ⊤ (p : Causal.Minkowski d) q := by
  rw [flat_le_top_subtype_iff, le_iff_of_convex (convex_domOpens hS)]
  exact ⟨fun h => h.2.2, fun h => ⟨p.2, q.2, h⟩⟩

/-- **When the domain of dependence is a future set**: `J⁺(D(S)) ⊆ D(S)` if and only if each null
height is unbounded below on `S`. -/
theorem Jplus_subset_dependenceDomain_iff (hS : CCPrime S) :
    (Causal.minkowski d).Jplus ⊤ ((Causal.minkowski d).dependenceDomain ⊤ S) ⊆
        (Causal.minkowski d).dependenceDomain ⊤ S ↔
      ∀ (u : PenroseSphere d) (c : ℝ), ∃ s ∈ S, minkB (nullVec u) s < c := by
  constructor
  · intro h u c
    obtain ⟨s, hs⟩ := hS.entire.meets 0 _ isFutureTimelike_vertical
    set p := (0 : Causal.Minkowski d) + s • ((1, 0) : Causal.Minkowski d) with hp
    have hpD : p ∈ (Causal.minkowski d).dependenceDomain ⊤ S :=
      Causal.Causality.subset_dependenceDomain (W := ⊤) (fun _ _ => trivial) hs
    set t := |minkB (nullVec u) p - c| with ht
    have hle : (Causal.minkowski d).le ⊤ p (p + ((t, 0) : Causal.Minkowski d)) := by
      rw [Causal.minkowski_le_top_iff]; simp [ht]
    obtain ⟨q, hq, hqc⟩ := ((mem_dependenceDomain_iff hS).1
      (h (Causal.Precausality.mem_Jplus.2 ⟨p, hpD, hle⟩)) u).1
    refine ⟨q, hq, hqc.trans_le ?_⟩
    have : minkB (nullVec u) (p + ((t, 0) : Causal.Minkowski d)) = minkB (nullVec u) p - t := by
      rw [minkB_nullVec, minkB_nullVec]; simp; ring
    rw [this]
    linarith [le_abs_self (minkB (nullVec u) p - c)]
  · rintro h q hq
    obtain ⟨p, hp, hpq⟩ := Causal.Precausality.mem_Jplus.1 hq
    rw [mem_dependenceDomain_iff hS] at hp ⊢
    refine fun u => ⟨h u _, ?_⟩
    obtain ⟨s, hs, h1⟩ := (hp u).2
    exact ⟨s, hs, (minkB_nullVec_le_of_le u hpq).trans_lt h1⟩

/-- `J⁺(D(S)) ⊆ D(S)` when each null height is unbounded below on `S`. -/
theorem Jplus_subset_dependenceDomain (hS : CCPrime S)
    (h : ∀ (u : PenroseSphere d) (c : ℝ), ∃ s ∈ S, minkB (nullVec u) s < c)
    {p q : Causal.Minkowski d} (hp : p ∈ domOpens S) (hpq : (Causal.minkowski d).le ⊤ p q) :
    q ∈ domOpens S := by
  have hp' : p ∈ (domOpens S : Set (Causal.Minkowski d)) := hp
  rw [coe_domOpens hS] at hp'
  show q ∈ (domOpens S : Set (Causal.Minkowski d))
  rw [coe_domOpens hS]
  exact (Jplus_subset_dependenceDomain_iff hS).2 h (Causal.Precausality.mem_Jplus.2 ⟨p, hp', hpq⟩)

end Domain

/-! ## § 2 The quotient -/

/-- `π : Ω → B` is the projection of a quotient `B = Γ∖Ω`: a covering, a local isometry, onto, with
the `Γ`-orbits for fibres. `Causal.Flat.IsQuotientOf B Γ Ω` says that `Ω` is `Γ`-invariant and that
such a `π` exists. -/
structure IsQuotProj (Γ : Subgroup (isom d)) {Ω : Opens (Causal.Minkowski d)} {B : Type u}
    [TopologicalSpace B] [ChartedSpace (Causal.Minkowski d) B] (π : Ω → B) : Prop where
  covering : IsCoveringMap π
  isometry : IsLocalIsometry d π
  surjective : Surjective π
  fibre : ∀ p q : Ω, π p = π q ↔ ∃ γ ∈ Γ, γ • (p : Causal.Minkowski d) = q

/-- A quotient has a projection. -/
theorem exists_isQuotProj {Γ : Subgroup (isom d)} {Ω : Opens (Causal.Minkowski d)} {B : Type u}
    [TopologicalSpace B] [ChartedSpace (Causal.Minkowski d) B] (h : IsQuotientOf B Γ Ω) :
    ∃ π : Ω → B, IsQuotProj Γ π :=
  let ⟨π, h1, h2, h3, h4⟩ := h.quot; ⟨π, h1, h2, h3, h4⟩

/-- Two maps with the same fibres, one the projection of a quotient, differ by an isometry. -/
theorem exists_isometry {Γ : Subgroup (isom d)} {Ω : Opens (Causal.Minkowski d)}
    {B : FlatSpacetime.{u} d} {B' : FlatSpacetime.{v} d} {π : Ω → B} {π' : Ω → B'}
    (hπ' : IsQuotProj Γ π') (hl : IsLocalIsometry d π) (hs : Surjective π)
    (hf : ∀ p q : Ω, π p = π q ↔ ∃ γ ∈ Γ, γ • (p : Causal.Minkowski d) = q) :
    ∃ Φ : B' → B, IsIsometricEmbedding d Φ ∧ Surjective Φ ∧ ∀ p, Φ (π' p) = π p := by
  have key : ∀ p, π (surjInv hπ'.surjective (π' p)) = π p := fun p =>
    (hf _ _).2 ((hπ'.fibre _ _).1 (surjInv_eq hπ'.surjective (π' p)))
  refine ⟨fun b => π (surjInv hπ'.surjective b), ⟨?_, ?_⟩, ?_, key⟩
  · refine Cla.cover_isLocalIsometry_of_comp_right hπ'.isometry hπ'.surjective ?_
    have e : (fun b => π (surjInv hπ'.surjective b)) ∘ π' = π := funext key
    rw [e]; exact hl
  · intro a b hab
    rw [← surjInv_eq hπ'.surjective a, ← surjInv_eq hπ'.surjective b]
    exact (hπ'.fibre _ _).2 ((hf _ _).1 hab)
  · intro b
    obtain ⟨p, rfl⟩ := hs b
    exact ⟨π' p, key p⟩

/-- For a quotient `B = Γ∖Ω`, a local isometry `Ω → B`, onto, with the `Γ`-orbits for fibres is a
projection: it is a covering. -/
theorem isQuotProj_of_fibre {Γ : Subgroup (isom d)} {Ω : Opens (Causal.Minkowski d)}
    {B : FlatSpacetime.{u} d} (hB : IsQuotientOf B Γ Ω) {π : Ω → B} (hl : IsLocalIsometry d π)
    (hs : Surjective π) (hf : ∀ p q : Ω, π p = π q ↔ ∃ γ ∈ Γ, γ • (p : Causal.Minkowski d) = q) :
    IsQuotProj Γ π := by
  obtain ⟨π', hπ'⟩ := exists_isQuotProj hB
  obtain ⟨Φ, hΦ, hΦs, hc⟩ := exists_isometry hπ' hl hs hf
  let e : B ≃ₜ B := (Equiv.ofBijective Φ ⟨hΦ.2, hΦs⟩).toHomeomorphOfContinuousOpen
    hΦ.1.continuous hΦ.1.isOpenMap
  refine ⟨?_, hl, hs, hf⟩
  have h := hπ'.covering.homeomorph_comp e
  rwa [show e ∘ π' = π from funext hc] at h

section Quotient

variable {Γ : Subgroup (isom d)} {S : Set (Causal.Minkowski d)}

/-- `D(S)` is `Γ`-invariant. -/
theorem invariant_domOpens (h : CCAction Γ S) : FlatQuotient.Invariant Γ (domOpens S) :=
  ⟨fun γ p hp => by
    have := Cla.cover_smul_mem_interior_dependenceDomain h.cc γ hp
    rwa [h.inv γ γ.2] at this⟩

/-- `Γ` acts on `D(S)` with space-like displacements, so freely and without `x ≤ γ x`. -/
theorem minkQ_pos (h : CCAction Γ S) {γ : isom d} (hγ : γ ∈ Γ) (h1 : γ ≠ 1)
    {x : Causal.Minkowski d} (hx : x ∈ domOpens S) : 0 < Causal.Flat.minkQ (γ • x - x) := by
  obtain ⟨f, -, rfl⟩ := isEntireAcausalGraph_iff.1 h.cc.entire
  exact Cla.cover_minkQ_pos h hγ h1 (interior_subset hx)

/-- `Γ` acts properly on `D(S)`. -/
theorem finite_smul_inter (h : CCAction Γ S) {K : Set (Causal.Minkowski d)} (hK : K ⊆ domOpens S)
    (hKc : IsCompact K) : {γ : isom d | γ ∈ Γ ∧ (γ • K ∩ K).Nonempty}.Finite := by
  obtain ⟨f, -, rfl⟩ := isEntireAcausalGraph_iff.1 h.cc.entire
  exact Cla.cover_finite_smul_inter h hK hKc

/-- Two points of `D(S)` are causally related through finitely many elements of `Γ`. -/
theorem finite_le_smul (h : CCAction Γ S) {x y : Causal.Minkowski d} (hx : x ∈ domOpens S)
    (hy : y ∈ domOpens S) : {γ : isom d | γ ∈ Γ ∧ (Causal.minkowski d).le ⊤ x (γ • y)}.Finite := by
  obtain ⟨f, -, rfl⟩ := isEntireAcausalGraph_iff.1 h.cc.entire
  exact Cla.cover_finite_le_smul h (interior_subset hx) (interior_subset hy)

/-- `D(S)` is in Barbot's domain `Ω(S)`, the component of the achronal domain of `Γ`. -/
theorem domOpens_le_omegaSOpens (h : CCAction Γ S) : domOpens S ≤ omegaSOpens Γ S := by
  obtain ⟨x, hx⟩ := h.nonempty
  show (domOpens S : Set (Causal.Minkowski d)) ⊆ omegaS Γ S
  rw [omegaS_eq h hx]
  exact (convex_domOpens h.cc).isPreconnected.subset_connectedComponentIn
    (subset_domOpens h.cc.entire hx) (interior_mono h.dependenceDomain_subset_UGamma)

/-- The canonical quotient, with its properties. -/
private theorem exists_canonical (h : CCAction Γ S) :
    ∃ (B : FlatSpacetime.{0} d) (π : domOpens S → B), IsQuotientOf B Γ (domOpens S) ∧
      IsQuotProj Γ π ∧ GH B ∧ (flatCausality d B).IsCauchySurface (π '' (Subtype.val ⁻¹' S)) ∧
      (flatCausality d B).IsAcausal (π '' (Subtype.val ⁻¹' S)) ∧
      ∀ (x : domOpens S) (y : B), (flatCausality d B).le ⊤ (π x) y →
        ∃ q, π q = y ∧ (flatCausality d (domOpens S)).le ⊤ x q := by
  haveI := invariant_domOpens h
  haveI : IsCancelSMul Γ (domOpens S) := by
    rw [isCancelSMul_iff_eq_one_of_smul_eq]
    intro γ x hx
    by_contra h1
    have h2 := minkQ_pos h γ.2 (fun e => h1 (Subtype.ext e)) x.2
    rw [show (γ : isom d) • (x : Causal.Minkowski d) = x from congrArg Subtype.val hx, sub_self,
      minkQ_zero] at h2
    exact lt_irrefl _ h2
  haveI : ProperlyDiscontinuousSMul Γ (domOpens S) :=
    properlyDiscontinuousSMul_of_finite fun K hK hKc => finite_smul_inter h hK hKc
  have hac : FlatQuotient.ActsAcausally Γ (domOpens S) := fun γ h1 x hx => by
    rw [le_domOpens_iff h.cc] at hx
    exact absurd (minkQ_pos h γ.2 (fun e => h1 (Subtype.ext e)) x.2)
      (not_lt.2 (le_top_iff_minkQ.1 hx).2)
  have hfin : ∀ x y : domOpens S,
      {γ : Γ | (flatCausality d (domOpens S)).le ⊤ x (γ • y)}.Finite := fun x y =>
    ((finite_le_smul h x.2 y.2).preimage Subtype.val_injective.injOn).subset fun γ hγ =>
      ⟨γ.2, (le_domOpens_iff h.cc _ _).1 hγ⟩
  have hne : (domOpens S : Set (Causal.Minkowski d)).Nonempty :=
    h.nonempty.mono (subset_domOpens h.cc.entire)
  have hconn : IsConnected (domOpens S : Set (Causal.Minkowski d)) :=
    ⟨hne, (convex_domOpens h.cc).isPreconnected⟩
  have hinv : ∀ γ : Γ, ∀ p ∈ (Subtype.val ⁻¹' S : Set (domOpens S)),
      γ • p ∈ (Subtype.val ⁻¹' S : Set (domOpens S)) := fun γ p hp => h.smul_mem γ.2 hp
  refine ⟨FlatQuotient.toFlatSpacetime Γ (domOpens S) hconn, FlatQuotient.proj Γ (domOpens S),
    FlatQuotient.isQuotientOf_toFlatSpacetime Γ _ hconn,
    ⟨FlatQuotient.isCoveringMap_proj Γ _, FlatQuotient.isLocalIsometry_proj Γ _,
      FlatQuotient.proj_surjective Γ _, fun _ _ => FlatQuotient.proj_eq_proj_iff'⟩,
    FlatQuotient.gh_toFlatSpacetime Γ _ hconn hac (globallyHyperbolic_domOpens h.cc.entire) hfin,
    FlatQuotient.isCauchySurface_image_of_isCauchySurfaceOn Γ _ hac (subset_domOpens h.cc.entire)
      (fun γ hγ p hp => h.smul_mem hγ hp) (isCauchySurfaceOn_domOpens h.cc.entire),
    FlatQuotient.isAcausal_image Γ _ hinv fun a ha b hb hab =>
      Subtype.ext (h.cc.entire.acausal _ ha _ hb ((le_domOpens_iff h.cc _ _).1 hab)),
    fun x y hxy => FlatQuotient.exists_lift_le Γ _ hxy⟩

/-- **The quotient `Γ∖D(S)` exists**, for `S` entire, acausal and null-saturated, `Γ` free and proper
on `S`. No loxodromic element is asked. -/
theorem exists_quotient_dependenceDomain (h : CCAction Γ S) :
    ∃ B : FlatSpacetime.{0} d, IsQuotientOf B Γ (domOpens S) :=
  let ⟨B, _, hB, _⟩ := exists_canonical h; ⟨B, hB⟩

variable {B : FlatSpacetime.{u} d} {π : domOpens S → B}

/-- The quotient `Γ∖D(S)` is globally hyperbolic, for any model `B` of the quotient. -/
theorem globallyHyperbolic (h : CCAction Γ S) (hπ : IsQuotProj Γ π) : GH B := by
  obtain ⟨B₀, π₀, -, hπ₀, hG, -⟩ := exists_canonical h
  obtain ⟨Φ, hΦ, hs, -⟩ := exists_isometry hπ₀ hπ.isometry hπ.surjective hπ.fibre
  exact Cla.cover_gh_of_isIsometricEmbedding_of_surjective hΦ hs hG

/-- `Γ∖S` is a Cauchy surface of `Γ∖D(S)`, for any model of the quotient and any projection. -/
theorem isCauchySurface_surface (h : CCAction Γ S) (hπ : IsQuotProj Γ π) :
    (flatCausality d B).IsCauchySurface (π '' (Subtype.val ⁻¹' S)) := by
  obtain ⟨B₀, π₀, -, hπ₀, -, hC, -⟩ := exists_canonical h
  obtain ⟨Φ, hΦ, hs, hc⟩ := exists_isometry hπ₀ hπ.isometry hπ.surjective hπ.fibre
  have hU : ((⊤ : Opens B) : Set B) = Φ '' ((⊤ : Opens B₀) : Set B₀) := by
    rw [Opens.coe_top, Opens.coe_top, image_univ, hs.range_eq]
  have := (hΦ.isEMorphism.isCauchySurfaceOn_image_iff hΦ.2.injOn le_rfl hU
    (subset_univ (π₀ '' (Subtype.val ⁻¹' S)))).1
    (Causal.Causality.isCauchySurfaceOn_top.2 hC)
  rw [image_image, funext hc] at this
  exact Causal.Causality.isCauchySurfaceOn_top.1 this

/-- `B` and `𝐌ⁿ`: `π x ≤ y` lifts from `x`. -/
theorem exists_le_lift (h : CCAction Γ S) (hπ : IsQuotProj Γ π) {x : domOpens S} {y : B}
    (hxy : (flatCausality d B).le ⊤ (π x) y) :
    ∃ q : domOpens S, π q = y ∧ (Causal.minkowski d).le ⊤ (x : Causal.Minkowski d) q := by
  obtain ⟨B₀, π₀, -, hπ₀, -, -, -, hl⟩ := exists_canonical h
  obtain ⟨Φ, hΦ, hs, hc⟩ := exists_isometry hπ₀ hπ.isometry hπ.surjective hπ.fibre
  obtain ⟨y, rfl⟩ := hs y
  have hrel := (hΦ.rel_iff ⊤ ⊤ (by rw [Opens.coe_top, Opens.coe_top, image_univ, hs.range_eq])
    (π₀ x) y).1
  rw [hc] at hrel
  obtain ⟨q, rfl, hq⟩ := hl x y (hrel.2 hxy)
  exact ⟨q, (hc q).symm, (le_domOpens_iff h.cc _ _).1 hq⟩

/-- **The causal order of `Γ∖D(S)`**: `π p ≤ π q` if and only if `p ≤ γ q` in `𝐌ⁿ` for some
`γ ∈ Γ`. -/
theorem le_iff (h : CCAction Γ S) (hπ : IsQuotProj Γ π) (p q : domOpens S) :
    (flatCausality d B).le ⊤ (π p) (π q) ↔
      ∃ γ ∈ Γ, (Causal.minkowski d).le ⊤ (p : Causal.Minkowski d) (γ • (q : Causal.Minkowski d)) := by
  constructor
  · intro hle
    obtain ⟨q', hq', hpq⟩ := exists_le_lift h hπ hle
    obtain ⟨γ, hγ, e⟩ := (hπ.fibre _ _).1 hq'.symm
    exact ⟨γ, hγ, e ▸ hpq⟩
  · rintro ⟨γ, hγ, hle⟩
    have hq' : γ • (q : Causal.Minkowski d) ∈ domOpens S := (invariant_domOpens h).smul_mem ⟨γ, hγ⟩ _ q.2
    rw [(hπ.fibre q ⟨_, hq'⟩).2 ⟨γ, hγ, rfl⟩]
    exact hπ.isometry.strongMorphism.le_of_mapsTo (mapsTo_univ _ _)
      ((le_domOpens_iff h.cc p ⟨_, hq'⟩).2 hle)

/-- The causal future of a point of `Γ∖D(S)` is the image of its causal future in `𝐌ⁿ`. -/
theorem Jplus_eq (h : CCAction Γ S) (hπ : IsQuotProj Γ π) (p : domOpens S) :
    (flatCausality d B).Jplus ⊤ {π p} =
      π '' (Subtype.val ⁻¹' (Causal.minkowski d).Jplus ⊤ {(p : Causal.Minkowski d)}) := by
  ext y
  rw [Causal.Precausality.mem_Jplus_singleton]
  constructor
  · intro hy
    obtain ⟨q, rfl, hq⟩ := exists_le_lift h hπ hy
    exact ⟨q, Causal.Precausality.mem_Jplus_singleton.2 hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact (le_iff h hπ p q).2 ⟨1, Γ.one_mem, by
      rw [one_smul]; exact Causal.Precausality.mem_Jplus_singleton.1 hq⟩

/-- `Γ∖S` is acausal. -/
theorem isAcausal_surface (h : CCAction Γ S) (hπ : IsQuotProj Γ π) :
    (flatCausality d B).IsAcausal (π '' (Subtype.val ⁻¹' S)) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  obtain ⟨γ, hγ, hle⟩ := (le_iff h hπ a b).1 hab
  exact (hπ.fibre b a).2 ⟨γ, hγ, (h.cc.entire.acausal _ ha _ (h.smul_mem hγ hb) hle).symm⟩ |>.symm

/-- The lift of `Γ∖S` is `S`. -/
theorem preimage_surface (h : CCAction Γ S) (hπ : IsQuotProj Γ π) :
    π ⁻¹' (π '' (Subtype.val ⁻¹' S)) = Subtype.val ⁻¹' S := by
  ext p
  constructor
  · rintro ⟨q, hqS, hqp⟩
    obtain ⟨γ, hγ, e⟩ := (hπ.fibre q p).1 hqp
    rw [mem_preimage, ← e]
    exact h.smul_mem hγ hqS
  · exact fun hp => ⟨p, hp, rfl⟩

/-- `Γ∖S` is closed. -/
theorem isClosed_surface (h : CCAction Γ S) (hπ : IsQuotProj Γ π) :
    IsClosed (π '' (Subtype.val ⁻¹' S)) := by
  rw [← (hπ.isometry.isOpenMap.isQuotientMap hπ.isometry.continuous hπ.surjective).isClosed_preimage,
    preimage_surface h hπ]
  obtain ⟨f, hf, hS⟩ := isEntireAcausalGraph_iff.1 h.cc.entire
  have : IsClosed S := by
    rw [hS]
    exact isClosed_eq continuous_fst (hf.lipschitzWith.continuous.comp continuous_snd)
  exact this.preimage continuous_subtype_val

/-- `Γ∖S` is connected. -/
theorem isConnected_surface (h : CCAction Γ S) (hπ : IsQuotProj Γ π) :
    IsConnected (π '' (Subtype.val ⁻¹' S)) := by
  refine IsConnected.image ?_ π hπ.isometry.continuous.continuousOn
  exact IsConnected.preimage_of_isOpenMap ⟨h.nonempty, h.isPreconnected⟩ Subtype.val_injective
    (domOpens S).isOpen.isOpenMap_subtype_val
    (by rw [Subtype.range_coe]; exact subset_domOpens h.cc.entire)

/-- **The Cauchy surface is the quotient `Γ∖S`**: `S → π(S)` is an open quotient map, whose fibres
are the `Γ`-orbits. -/
theorem isOpenQuotientMap_surface (h : CCAction Γ S) (hπ : IsQuotProj Γ π) :
    ∃ σ : S → π '' (Subtype.val ⁻¹' S), IsOpenQuotientMap σ ∧
      (∀ x : S, (σ x : B) = π ⟨x, subset_domOpens h.cc.entire x.2⟩) ∧
      ∀ x y : S, σ x = σ y ↔ ∃ γ ∈ Γ, γ • (x : Causal.Minkowski d) = y := by
  have hsub := subset_domOpens h.cc.entire
  let σ : S → π '' (Subtype.val ⁻¹' S) := fun x => ⟨π ⟨x, hsub x.2⟩, ⟨x, hsub x.2⟩, x.2, rfl⟩
  refine ⟨σ, ⟨?_, ?_, ?_⟩, fun x => rfl, fun x y => ?_⟩
  · rintro ⟨_, p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, rfl⟩
  · exact (hπ.isometry.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  · intro U hU
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
    refine isOpen_induced_iff.2 ⟨π '' (Subtype.val ⁻¹' V),
      hπ.isometry.isOpenMap _ (hV.preimage continuous_subtype_val), ?_⟩
    ext ⟨b, hb⟩
    constructor
    · rintro ⟨p, hpV, hpb⟩
      have hpS : p ∈ (Subtype.val ⁻¹' S : Set (domOpens S)) := by
        rw [← preimage_surface h hπ, mem_preimage, hpb]; exact hb
      exact ⟨⟨p, hpS⟩, hpV, Subtype.ext hpb⟩
    · rintro ⟨x, hx, hxb⟩
      exact ⟨⟨x, hsub x.2⟩, hx, congrArg Subtype.val hxb⟩
  · exact Subtype.ext_iff.trans (hπ.fibre _ _)

/-- **A part of `Γ∖S` is compact** when it is covered by the translates of a compact part of `S`:
`A ⊆ S`, `K ⊆ A` compact, `A ⊆ ΓK`. For `A = S` this is the compactness of `Γ∖S`. -/
theorem isCompact_image (hS : IsEntireAcausalGraph S) (hπ : IsQuotProj Γ π)
    {A K : Set (Causal.Minkowski d)} (hA : A ⊆ S) (hKA : K ⊆ A) (hK : IsCompact K)
    (hAK : ∀ x ∈ A, ∃ γ ∈ Γ, ∃ y ∈ K, γ • y = x) : IsCompact (π '' (Subtype.val ⁻¹' A)) := by
  have hsub : K ⊆ domOpens S := (hKA.trans hA).trans (subset_domOpens hS)
  have hK' : IsCompact (Subtype.val ⁻¹' K : Set (domOpens S)) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hsub)]
    exact hK
  have : π '' (Subtype.val ⁻¹' A) = π '' (Subtype.val ⁻¹' K) := by
    refine Subset.antisymm ?_ (image_mono (preimage_mono hKA))
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨γ, hγ, y, hy, hyp⟩ := hAK p hp
    exact ⟨⟨y, hsub hy⟩, hy, (hπ.fibre _ _).2 ⟨γ, hγ, hyp⟩⟩
  rw [this]
  exact hK'.image hπ.isometry.continuous

/-- **The quotient of the domain of dependence.** For `S ⊆ 𝐌ⁿ` entire, acausal and null-saturated,
`Γ`-invariant, with `Γ` free and proper on `S`: `D(S)`, the domain of dependence, is open and convex,
and there is a flat spacetime `B = Γ∖D(S)`, globally hyperbolic, in which `Γ∖S` is an acausal Cauchy
surface. The last clause holds for every model of the quotient, in any universe, and every
projection. -/
theorem quotient_dependenceDomain (h : CCAction Γ S) :
    (domOpens S : Set (Causal.Minkowski d)) = (Causal.minkowski d).dependenceDomain ⊤ S ∧
      Convex ℝ (domOpens S : Set (Causal.Minkowski d)) ∧
      (∃ B : FlatSpacetime.{0} d, IsQuotientOf B Γ (domOpens S)) ∧
      ∀ B : FlatSpacetime.{u} d, IsQuotientOf B Γ (domOpens S) →
        GH B ∧ ∀ π : domOpens S → B, IsQuotProj Γ π →
          (flatCausality d B).IsCauchySurface (π '' (Subtype.val ⁻¹' S)) ∧
          (flatCausality d B).IsAcausal (π '' (Subtype.val ⁻¹' S)) ∧
          π ⁻¹' (π '' (Subtype.val ⁻¹' S)) = Subtype.val ⁻¹' S := by
  refine ⟨coe_domOpens h.cc, convex_domOpens h.cc, exists_quotient_dependenceDomain h,
    fun B hB => ⟨?_, fun π hπ => ⟨isCauchySurface_surface h hπ, isAcausal_surface h hπ,
      preimage_surface h hπ⟩⟩⟩
  obtain ⟨π, hπ⟩ := exists_isQuotProj hB
  exact globallyHyperbolic h hπ

end Quotient

/-! ## § 3 Dimension three: the surface, the holonomy, and `B` as an `𝔼₀`-manifold -/

section Three

open E0CBG

variable {Γ : Subgroup (isom 2)} {S : Set (Causal.Minkowski 2)}

/-- `Γ∖S` is space-like Lipschitz when `S` is. -/
theorem isSpacelikeLipschitz_surface {B : FlatSpacetime.{u} 2} {π : domOpens S → B}
    (h : CCAction Γ S) (hπ : IsQuotProj Γ π) (hL : IsSpacelikeLipschitzIn ⊤ S) :
    IsSpacelikeLipschitz 2 (π '' (Subtype.val ⁻¹' S)) := by
  refine BTZHolInj.isSpacelikeLipschitz_of_preimage hπ.isometry (fun _ _ => hπ.surjective _) ?_
  rw [preimage_surface h hπ]
  exact BTZHolInj.isSpacelikeLipschitz_val hL

/-- **The holonomy of `Γ∖D(S)`**: a developing pair `(𝒟, ρ)`, `𝒟` injective of image `D(S)`, `ρ` an
isomorphism of the deck group of the universal cover onto `Γ`. So `π₁(Γ∖D(S)) ≅ Γ`. -/
theorem exists_devPair {B : FlatSpacetime.{0} 2} (h : CCAction Γ S)
    (hB : IsQuotientOf B Γ (domOpens S)) (b₀ : B) :
    ∃ (D : Causal.UniversalCover B b₀ → Causal.Minkowski 2)
      (ρ : Causal.Deck (Causal.UniversalCover.proj B b₀) →* isom 2) (π : domOpens S → B),
      IsDevelopingPair b₀ D ρ ∧ Injective D ∧ range D = domOpens S ∧ Injective ρ ∧ ρ.range = Γ ∧
        IsQuotProj Γ π ∧ ∀ (z) (p : domOpens S), D z = p → Causal.UniversalCover.proj B b₀ z = π p := by
  obtain ⟨D, ρ, π, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    BTZHolInj.exists_devPair_proj_of_isQuotientOf B b₀ hB (convex_domOpens h.cc)
      (h.nonempty.mono (subset_domOpens h.cc.entire))
  exact ⟨D, ρ, π, h1, h2, h3, h4, h5, isQuotProj_of_fibre hB h6 h7 h8, h9⟩

/-- `Γ∖D(S)` as an `𝔼₀`-manifold without singular line: globally hyperbolic, with the Cauchy
surface `Γ∖S`, for the causality of the class. -/
theorem flatE0_package {B : FlatSpacetime.{0} 2} {π : domOpens S → B} (h : CCAction Γ S)
    (hπ : IsQuotProj Γ π) :
    (CE (E0AbsMax.FlatE0 B)).GloballyHyperbolic ∧
      (CE (E0AbsMax.FlatE0 B)).IsCauchySurface (π '' (Subtype.val ⁻¹' S)) := by
  have hce := E0BluntSpear.ce_flatE0_eq B
  have h1 : (flatCausality 2 B).GloballyHyperbolic := globallyHyperbolic h hπ
  have h2 := isCauchySurface_surface h hπ
  rw [← hce] at h1 h2
  exact ⟨h1, h2⟩

end Three

/-! ## § 4 Instances: the hyperboloid -/

section Instances

/-- The hyperboloid `{⟨x, x⟩ = −1, t > 0}`. -/
local notation "ℋ" d => (Causal.Flat.graph (hyperboloid d) : Set (Causal.Minkowski d))

/-- `D(ℋ) = I⁺(0)`. -/
theorem domOpens_hyperboloid (hd : 0 < d) : domOpens (ℋ d) = futureTimelikeCone d :=
  Opens.ext (by
    rw [coe_domOpens ccPrime_graph_hyperboloid, dependenceDomain_hyperboloid hd]; rfl)

/-- Each null height is unbounded below on `ℋ`. -/
theorem exists_minkB_lt_hyperboloid (u : PenroseSphere d) (c : ℝ) :
    ∃ s ∈ ℋ d, minkB (nullVec u) s < c := by
  refine ⟨(hyperboloid d ((-|c|) • (u : EuclideanSpace ℝ (Fin d))),
    (-|c|) • (u : EuclideanSpace ℝ (Fin d))), rfl, ?_⟩
  rw [minkB_nullVec, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_penroseSphere]
  have := hyperboloid_pos (d := d) ((-|c|) • (u : EuclideanSpace ℝ (Fin d)))
  simp only
  linarith [neg_abs_le c]

/-- **An instance**: `S = ℋ` in `𝐌³` and `Γ` the image in `SO₀(1, 2)` of the subgroup of level 4 of
`SL₂(ℤ)`. All the hypotheses hold, `Γ` has an element `≠ 1`, the image of `(1 4; 0 1)`, and
`B = Γ∖I⁺(0)` is globally hyperbolic with the Cauchy surface `Γ∖ℋ`. -/
theorem exists_level_four :
    CCAction (gamma4 0) (ℋ 2) ∧ upperIsom (n := 0) 4 ∈ gamma4 0 ∧ upperIsom (n := 0) 4 ≠ 1 ∧
      ∃ (B : FlatSpacetime.{0} 2) (π : domOpens (ℋ 2) → B),
        IsQuotientOf B (gamma4 0) (futureTimelikeCone 2) ∧ IsQuotProj (gamma4 0) π ∧ GH B ∧
        (flatCausality 2 B).IsCauchySurface (π '' (Subtype.val ⁻¹' ℋ 2)) := by
  have h : CCAction (gamma4 0) (ℋ 2) := ccAction_gamma4
  obtain ⟨B, hB⟩ := exists_quotient_dependenceDomain h
  obtain ⟨π, hπ⟩ := exists_isQuotProj hB
  refine ⟨h, upperIsom_mem, upperIsom_ne_one, B, π, ?_, hπ, globallyHyperbolic h hπ,
    isCauchySurface_surface h hπ⟩
  rwa [domOpens_hyperboloid two_pos] at hB

/-- `D(S)` is not `Ω(S)` in general: for the trivial group and `S = ℋ`, `D(S) = I⁺(0)` and
`Ω(S) = 𝐌³`. -/
theorem domOpens_ne_omegaSOpens :
    CCAction (⊥ : Subgroup (isom 2)) (ℋ 2) ∧ domOpens (ℋ 2) ≠ omegaSOpens ⊥ (ℋ 2) := by
  have h : CCAction (⊥ : Subgroup (isom 2)) (ℋ 2) := ccAction_bot ccPrime_graph_hyperboloid
  refine ⟨h, fun e => ?_⟩
  obtain ⟨x, hx⟩ := h.nonempty
  have h1 : omegaGamma (⊥ : Subgroup (isom 2)) = univ := by
    have : UGamma (⊥ : Subgroup (isom 2)) = univ :=
      eq_univ_of_forall fun x γ hγ h1 => absurd (Subgroup.mem_bot.1 hγ) h1
    rw [omegaGamma, this, interior_univ]
  have h2 : (0 : Causal.Minkowski 2) ∈ omegaSOpens ⊥ (ℋ 2) := by
    show _ ∈ omegaS ⊥ (ℋ 2)
    rw [omegaS_eq h hx, h1, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  rw [← e, domOpens_hyperboloid two_pos] at h2
  have h3 : IsFutureTimelike (0 : Causal.Minkowski 2) := h2
  exact absurd h3.1 (lt_irrefl _)

end Instances

end DomainQuotient

end GX
