import GX.Lorentz.SlicePushOffNoncompact

/-!
# BBS § 7.2 and § 6.4, research: replacing the graph of a sided surface by another one in a static chart

Target `T-bbs-s7-graph-replace` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N69 §§ 3–4). No ledger label is marked: this is a tool for
`bbscor:hs_sphere_lemma_surgery_key_spacetime` (`colI_v1.tex` l.3042) and
`bbsrem:defined_cauchy_surfaces_smooth` (l.2469–2474). **0 `sorry`**, standard axioms only.

> in a static chart, a sided surface that is the graph of `f` becomes that of `g`, `g = f` off a
> compact set, by a vertical homeomorphism of `M`; it keeps sides, and space-likeness if `g` has the
> clauses of record (N69 § 3)

## Main declarations

* **`GX.GraphReplace.exists_graph_replace`**, the target, every clause in one statement.
* `GX.GraphReplace.IsReplacement e f g c R a b N`: the data, without any surface: `f` and `g` strict on
  the base ball `ball c.2 R`, equal off the compact `N` in it, with values in `]a, b[` over `N`,
  `[a, b]` inside the ball. `exists_isReplacement` gives it from the hypotheses of the title. From it:
  - `IsReplacement.homeo`, the homeomorphism of `M`: over `N`, `t ↦ bend a b (f y) (g y) t`, affine on
    `[a, f y]` and on `[f y, b]`; the identity elsewhere. `homeo_symm`: the inverse is the replacement of
    `g` by `f`. `displacement`: `t` moves by `(g − f) τ`, `0 ≤ τ ≤ 1`.
  - `graph_image`, `isSided_image`, `image_union`, `mem_sing_iff`: graph, sides, their union, lines.
  - `clausesAt_image_iff`: off `sharpen.supp`, the part of `[a, b]` over the closure `moved` of
    `{g ≠ f}`, the clauses of record of `h(S)` are those of `S`; `mem_image_cases`: a point of `h(S)`
    is over `moved`, on the graph of `g`, or is a point of `S` near which nothing changes.
  - `isSpacelikeSurface_image`: the last clause, over the closure of `{g ≠ f}` (see (a) below).
* `GX.GraphReplace.sides_iff`: the sides in a ball of a static chart not centred on `S`.
* `GX.GraphReplace.clausesAt_of_strict`, `clausesAt_of_hasSlopeLT`: on a strict graph only the `C¹`
  clause at the regular points is left; a graph of slope `< 1` has all the clauses.
* To compose: `IsReplacement.push`, the isotopy `f + u (g − f)`, `0 ≤ u ≤ 1`; `isPushStep`: with `f ≤ g`
  it is a `GX.SlicePushOff.IsPushStep` of amplitude `1`, `isPushStep_dual` with `g ≤ f` for `C.dual`;
  `exists_room`: a bound on `|g − f|` that makes the isotopy change a continuous function by at most
  `ε`; `IsRaising`, `isPushChain`, `isPushRoom`: a sequence of replacements upwards, each of the surface
  already replaced, is a chain, and with room it has a limit homeomorphism with the sides
  (`GX.SlicePushOffSeq.IsPushRoom.exists_limit`, `IsPushSeq.sided`).
* `GX.GraphReplace.exists_isReplacement_bump`: at every point of every space-like surface of record, line
  points included, the hypotheses on the chart, `f` and `g` hold with `g = f + rβ`, `r` small, of either
  sign (not the sides, which such a surface need not have).
* Instance: `GX.GraphReplace.exists_graph_replace_instance`, `ℝ × HypPlaneCone θ`, a level, at the
  particle, which `h` moves along itself; `exists_isPushRoom_instance` for the infinite composition.
* `GX.GraphReplace.exists_corner_replacement`: the closure is needed in the last clause.

## Hypothesis checklist

| the target | here |
|---|---|
| `A` a Hausdorff particle structure at κ = −1 | ⚠ weakened: `T2Space M`; of `A` only a static chart is used |
| `C` its Causality of record | ✓ any `C` with `C.toPrecausality = A.precausality` |
| `e` a static chart | ✓ `IsStaticChart A e a₀ ν w₀` |
| `S` with sides `P`, `F` | ✓ `IsSided C S P F`; nothing else: `S` may be rough, no smoothness of `f` |
| on a ball `B` of the target, `S` the graph of `f` | ✓ any centre `c`, on `S` or not |
| `f`, `g` strict | ✓ on the base ball |
| `g = f` off a compact set, both graphs over it in `B` | ✓ `N` |
| `h` vertical, the identity off a compact part of `e⁻¹(B)`, keeping the singular set | ✓ |
| `h(S)` the graph of `g` on `B`, with the sides `h(P)`, `h(F)`, `P ∪ S ∪ F` unchanged | ✓ |
| `|t(h z) − t(z)| ≤ max |g − f|` | ✓ stronger: `≤ |g − f|` at the base point of `z`, and `≤ ε` for every bound `ε` of `|g − f|` over `N` |
| if `S` is a space-like surface of record and `h(S)` has the clauses of record over the closure of `{g ≠ f}`, `h(S)` is one | ✓ the closure is needed, see (a) |

## SCOPE (disclosed)

* **(a) The closure in the last clause.** With the clauses asked only where `g ≠ f` it is false: `g` may
  have a corner along the edge of `{g ≠ f}`, where `g = f`: `exists_corner_replacement`, in `ũAdS₃`, `f = 0`,
  `g = max(0, (cos² σ − 1/2)/4)`, all the other hypotheses true. At the
  points of the closure only the `C¹` clause, and only at the regular ones, is to be checked.
* **(b) The sign.** `exists_graph_replace` asks none of `g − f`. The compositions, finite or infinite,
  are given for replacements all upwards; of those downwards only the step, `isPushStep_dual`.
* **(c) Not here**: that a further surface is a strict graph on the ball of the next chart, which
  `isPushRoom` asks for a ball fixed beforehand (`IsGraphAt` gives one that depends on the surface; for a
  single replacement on the same ball it is `graph_image`); that a limit is
  space-like of record; that `h(S)` is a Cauchy surface.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports (DEC-33).
-/

noncomputable section

open Set Filter Topology Metric
open GX.SingularChartStructure GX.SlicePush GX.SlicePushOff

namespace GX.GraphReplace

/-- `ℝ²`, the gnomonic coordinate plane of the hemisphere. -/
local notation "𝔼" => EuclideanSpace ℝ (Fin 2)

/-! ## 1. The piecewise linear map of a segment -/

section Bend

/-- The tent: `0` off `[a, b]`, `1` at `u`, affine on `[a, u]` and on `[u, b]`. -/
def tent (a b u t : ℝ) : ℝ := max 0 (min ((t - a) / (u - a)) ((b - t) / (b - u)))

/-- **The piecewise linear map** of `ℝ`, the identity off `[a, b]`, that sends `u` to `v`. -/
def bend (a b u v t : ℝ) : ℝ := t + (v - u) * tent a b u t

variable {a b u v t : ℝ}

theorem tent_nonneg (a b u t : ℝ) : 0 ≤ tent a b u t := le_max_left _ _

theorem tent_le_one (hu : u ∈ Ioo a b) (t : ℝ) : tent a b u t ≤ 1 := by
  have h1 : 0 < u - a := sub_pos.2 hu.1
  have h2 : 0 < b - u := sub_pos.2 hu.2
  refine max_le zero_le_one ?_
  rcases le_total t u with h | h
  · exact (min_le_left _ _).trans ((div_le_one h1).2 (by linarith))
  · exact (min_le_right _ _).trans ((div_le_one h2).2 (by linarith))

theorem tent_of_le (hu : u ∈ Ioo a b) (h0 : a ≤ t) (h : t ≤ u) :
    tent a b u t = (t - a) / (u - a) := by
  have h1 : 0 < u - a := sub_pos.2 hu.1
  have h2 : 0 < b - u := sub_pos.2 hu.2
  have k1 : (t - a) / (u - a) ≤ 1 := (div_le_one h1).2 (by linarith)
  have k2 : 1 ≤ (b - t) / (b - u) := (one_le_div h2).2 (by linarith)
  rw [tent, min_eq_left (k1.trans k2), max_eq_right (div_nonneg (by linarith) h1.le)]

theorem tent_of_ge (hu : u ∈ Ioo a b) (h0 : t ≤ b) (h : u ≤ t) :
    tent a b u t = (b - t) / (b - u) := by
  have h1 : 0 < u - a := sub_pos.2 hu.1
  have h2 : 0 < b - u := sub_pos.2 hu.2
  have k1 : (b - t) / (b - u) ≤ 1 := (div_le_one h2).2 (by linarith)
  have k2 : 1 ≤ (t - a) / (u - a) := (one_le_div h1).2 (by linarith)
  rw [tent, min_eq_right (k1.trans k2), max_eq_right (div_nonneg (by linarith) h2.le)]

theorem tent_eq_zero (hu : u ∈ Ioo a b) (h : t ∉ Icc a b) : tent a b u t = 0 := by
  have h1 : 0 < u - a := sub_pos.2 hu.1
  have h2 : 0 < b - u := sub_pos.2 hu.2
  refine max_eq_left ?_
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) h1.le)
  · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) h2.le)

theorem tent_self (hu : u ∈ Ioo a b) : tent a b u u = 1 := by
  rw [tent_of_le hu hu.1.le le_rfl, div_self (sub_pos.2 hu.1).ne']

theorem bend_self (hu : u ∈ Ioo a b) : bend a b u v u = v := by
  rw [bend, tent_self hu]; ring

theorem bend_same (a b u t : ℝ) : bend a b u u t = t := by simp [bend]

theorem bend_eq_self (hu : u ∈ Ioo a b) (h : t ∉ Icc a b) : bend a b u v t = t := by
  rw [bend, tent_eq_zero hu h, mul_zero, add_zero]

theorem bend_of_le (hu : u ∈ Ioo a b) (h0 : a ≤ t) (h : t ≤ u) :
    bend a b u v t = a + (t - a) / (u - a) * (v - a) := by
  have h1 : u - a ≠ 0 := (sub_pos.2 hu.1).ne'
  rw [bend, tent_of_le hu h0 h]; field_simp; ring

theorem bend_of_ge (hu : u ∈ Ioo a b) (h0 : t ≤ b) (h : u ≤ t) :
    bend a b u v t = b - (b - t) / (b - u) * (b - v) := by
  have h1 : b - u ≠ 0 := (sub_pos.2 hu.2).ne'
  rw [bend, tent_of_ge hu h0 h]; field_simp; ring

/-- The part of `[a, b]` before `u` goes to the part before `v`. -/
theorem bend_mem_left (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) (h0 : a ≤ t) (h : t < u) :
    a ≤ bend a b u v t ∧ bend a b u v t < v := by
  have h1 : 0 < u - a := sub_pos.2 hu.1
  have h2 : 0 < v - a := sub_pos.2 hv.1
  have k0 : 0 ≤ (t - a) / (u - a) := div_nonneg (by linarith) h1.le
  have k1 : (t - a) / (u - a) < 1 := (div_lt_one h1).2 (by linarith)
  rw [bend_of_le hu h0 h.le]
  exact ⟨by nlinarith, by nlinarith⟩

theorem bend_mem_right (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) (h0 : t ≤ b) (h : u < t) :
    v < bend a b u v t ∧ bend a b u v t ≤ b := by
  have h1 : 0 < b - u := sub_pos.2 hu.2
  have h2 : 0 < b - v := sub_pos.2 hv.2
  have k0 : 0 ≤ (b - t) / (b - u) := div_nonneg (by linarith) h1.le
  have k1 : (b - t) / (b - u) < 1 := (div_lt_one h1).2 (by linarith)
  rw [bend_of_ge hu h0 h.le]
  exact ⟨by nlinarith, by nlinarith⟩

theorem bend_mem_Icc (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) (h : t ∈ Icc a b) :
    bend a b u v t ∈ Icc a b := by
  rcases lt_trichotomy t u with h' | rfl | h'
  · have := bend_mem_left hu hv h.1 h'
    exact ⟨this.1, this.2.le.trans hv.2.le⟩
  · rw [bend_self hu]; exact ⟨hv.1.le, hv.2.le⟩
  · have := bend_mem_right hu hv h.2 h'
    exact ⟨hv.1.le.trans this.1.le, this.2⟩

theorem bend_lt_of_lt (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) (h : t < u) : bend a b u v t < v := by
  by_cases h0 : a ≤ t
  · exact (bend_mem_left hu hv h0 h).2
  · rw [bend_eq_self hu fun h' => h0 h'.1]; linarith [hv.1]

theorem lt_bend_of_lt (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) (h : u < t) : v < bend a b u v t := by
  by_cases h0 : t ≤ b
  · exact (bend_mem_right hu hv h0 h).1
  · rw [bend_eq_self hu fun h' => h0 h'.2]; linarith [hv.2]

/-- **The order with respect to the marked point is kept.** -/
theorem bend_iff (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) (t : ℝ) :
    (bend a b u v t = v ↔ t = u) ∧ (v < bend a b u v t ↔ u < t) ∧
      (bend a b u v t < v ↔ t < u) := by
  rcases lt_trichotomy t u with h | rfl | h
  · have := bend_lt_of_lt hu hv h
    exact ⟨iff_of_false this.ne h.ne, iff_of_false this.not_gt h.not_gt, iff_of_true this h⟩
  · simp [bend_self hu]
  · have := lt_bend_of_lt hu hv h
    exact ⟨iff_of_false this.ne' h.ne', iff_of_true this h, iff_of_false this.not_gt h.not_gt⟩

/-- The inverse of `bend a b u v` is `bend a b v u`. -/
theorem bend_bend (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) (t : ℝ) :
    bend a b v u (bend a b u v t) = t := by
  have h1 : u - a ≠ 0 := (sub_pos.2 hu.1).ne'
  have h2 : v - a ≠ 0 := (sub_pos.2 hv.1).ne'
  have h3 : b - u ≠ 0 := (sub_pos.2 hu.2).ne'
  have h4 : b - v ≠ 0 := (sub_pos.2 hv.2).ne'
  by_cases ht : t ∈ Icc a b
  swap
  · rw [bend_eq_self hu ht, bend_eq_self hv ht]
  rcases lt_trichotomy t u with h | rfl | h
  · have k := bend_mem_left hu hv ht.1 h
    rw [bend_of_le hv k.1 k.2.le, bend_of_le hu ht.1 h.le]
    field_simp; ring
  · rw [bend_self hu, bend_self hv]
  · have k := bend_mem_right hu hv ht.2 h
    rw [bend_of_ge hv k.2 k.1.le, bend_of_ge hu ht.2 h.le]
    field_simp; ring

end Bend

/-! ## 2. The replacement in the model -/

section Model

variable {X : Type*}

open Classical in
/-- **The replacement in `ℝ × X`**: over `N`, `(t, y)` goes to `(bend a b (f y) (g y) t, y)`. -/
def replaceFun (a b : ℝ) (N : Set X) (f g : X → ℝ) (p : ℝ × X) : ℝ × X :=
  if p.2 ∈ N then (bend a b (f p.2) (g p.2) p.1, p.2) else p

variable {a b : ℝ} {N : Set X} {f g : X → ℝ}

theorem replaceFun_of_mem {p : ℝ × X} (h : p.2 ∈ N) :
    replaceFun a b N f g p = (bend a b (f p.2) (g p.2) p.1, p.2) := if_pos h

theorem replaceFun_of_notMem {p : ℝ × X} (h : p.2 ∉ N) : replaceFun a b N f g p = p := if_neg h

theorem replaceFun_snd (a b : ℝ) (N : Set X) (f g : X → ℝ) (p : ℝ × X) :
    (replaceFun a b N f g p).2 = p.2 := by
  unfold replaceFun; split_ifs <;> rfl

theorem replaceFun_replaceFun (hf : ∀ y ∈ N, f y ∈ Ioo a b) (hg : ∀ y ∈ N, g y ∈ Ioo a b)
    (p : ℝ × X) : replaceFun a b N g f (replaceFun a b N f g p) = p := by
  by_cases h : p.2 ∈ N
  · rw [replaceFun_of_mem (p := replaceFun a b N f g p) (by rwa [replaceFun_snd]),
      replaceFun_snd, replaceFun_of_mem h]
    exact Prod.ext (bend_bend (hf _ h) (hg _ h) _) rfl
  · rw [replaceFun_of_notMem h, replaceFun_of_notMem h]

theorem replaceFun_eq_self (hf : ∀ y ∈ N, f y ∈ Ioo a b) {p : ℝ × X} (h : p ∉ Icc a b ×ˢ N) :
    replaceFun a b N f g p = p := by
  by_cases hN : p.2 ∈ N
  · rw [replaceFun_of_mem hN, bend_eq_self (hf _ hN) fun h' => h ⟨h', hN⟩]
  · exact replaceFun_of_notMem hN

/-- **Continuity, with a parameter.** -/
theorem continuous_replaceFun [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
    {G : Y → X → ℝ} {D : Set X} (hN : IsClosed N) (hD : IsOpen D) (hND : N ⊆ D)
    (hf : ContinuousOn f D) (hG : ContinuousOn (fun q : Y × X => G q.1 q.2) (univ ×ˢ D))
    (hoff : ∀ r, ∀ y ∈ D, y ∉ N → G r y = f y) (hfN : ∀ y ∈ D, f y ∈ Ioo a b) :
    Continuous fun q : Y × (ℝ × X) => replaceFun a b N f (G q.1) q.2 := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases hq : q.2.2 ∈ D
  · have hc2 : ContinuousAt (fun q : Y × (ℝ × X) => q.2.2) q := by fun_prop
    have hnhds : ∀ᶠ q' : Y × (ℝ × X) in 𝓝 q, q'.2.2 ∈ D := hc2.eventually (hD.mem_nhds hq)
    have h1 : ContinuousAt (fun q : Y × (ℝ × X) => f q.2.2) q :=
      ContinuousAt.comp (f := fun q : Y × (ℝ × X) => q.2.2) (hf.continuousAt (hD.mem_nhds hq)) hc2
    have h2 : ContinuousAt (fun q : Y × (ℝ × X) => G q.1 q.2.2) q :=
      ContinuousAt.comp (g := fun q : Y × X => G q.1 q.2)
        (f := fun q : Y × (ℝ × X) => (q.1, q.2.2))
        (hG.continuousAt ((isOpen_univ.prod hD).mem_nhds ⟨trivial, hq⟩)) (by fun_prop)
    have h3 : ContinuousAt (fun q : Y × (ℝ × X) => q.2.1) q := by fun_prop
    have hu := hfN _ hq
    have ht : ContinuousAt (fun q : Y × (ℝ × X) => tent a b (f q.2.2) q.2.1) q := by
      unfold tent
      exact continuousAt_const.max (((h3.sub continuousAt_const).div (h1.sub continuousAt_const)
        (sub_pos.2 hu.1).ne').min ((continuousAt_const.sub h3).div (continuousAt_const.sub h1)
        (sub_pos.2 hu.2).ne'))
    refine ContinuousAt.congr_of_eventuallyEq
      ((h3.add ((h2.sub h1).mul ht)).prodMk hc2) (hnhds.mono fun q' hq' => ?_)
    by_cases h : q'.2.2 ∈ N
    · exact replaceFun_of_mem h
    · refine (replaceFun_of_notMem h).trans (Prod.ext ?_ rfl)
      show q'.2.1 = q'.2.1 + (G q'.1 q'.2.2 - f q'.2.2) * _
      rw [hoff _ _ hq' h, sub_self, zero_mul, add_zero]
  · have hnhds : ∀ᶠ q' : Y × (ℝ × X) in 𝓝 q, q'.2.2 ∉ N :=
      (by fun_prop : ContinuousAt (fun q : Y × (ℝ × X) => q.2.2) q).eventually
        (hN.isOpen_compl.mem_nhds fun h => hq (hND h))
    exact ContinuousAt.congr_of_eventuallyEq continuousAt_snd
      (hnhds.mono fun q' hq' => replaceFun_of_notMem hq')

end Model

/-! ## 3. The data of a replacement, and its homeomorphisms -/

section Data

variable {M : Type*} [TopologicalSpace M] {X : Type} [MetricSpace X]
  {e : OpenPartialHomeomorph M (ℝ × X)} {f g : X → ℝ} {c : ℝ × X} {R a b : ℝ} {N : Set X}

/-- **The data of a replacement** of the graph of `f` by that of `g` in the chart `e`, without any
surface: the ball `ball c R` of the target, `f` and `g` strict on the base ball, equal off the
compact part `N` of it, with values in `]a, b[` over `N`, `[a, b]` inside the ball. -/
structure IsReplacement (e : OpenPartialHomeomorph M (ℝ × X)) (f g : X → ℝ) (c : ℝ × X)
    (R a b : ℝ) (N : Set X) : Prop where
  ball_subset : ball c R ⊆ e.target
  strict_left : ∀ y ∈ ball c.2 R, ∀ y' ∈ ball c.2 R, y ≠ y' → |f y - f y'| < dist y y'
  strict_right : ∀ y ∈ ball c.2 R, ∀ y' ∈ ball c.2 R, y ≠ y' → |g y - g y'| < dist y y'
  isCompact : IsCompact N
  subset : N ⊆ ball c.2 R
  eq_off : ∀ y ∈ ball c.2 R, y ∉ N → g y = f y
  lo : c.1 - R < a
  hi : b < c.1 + R
  mem_left : ∀ y ∈ N, f y ∈ Ioo a b
  mem_right : ∀ y ∈ N, g y ∈ Ioo a b

theorem mem_Ioo_of_convex {s A B l d : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hA : A ∈ Ioo l d)
    (hB : B ∈ Ioo l d) : A + s * (B - A) ∈ Ioo l d := by
  have := (convex_Ioo l d).add_smul_sub_mem hA hB ⟨h0, h1⟩
  rwa [smul_eq_mul] at this

/-- The clamp of `u` to `[0, 1]`. -/
def clamp (u : ℝ) : ℝ := max 0 (min 1 u)

theorem clamp_nonneg (u : ℝ) : 0 ≤ clamp u := le_max_left _ _

theorem clamp_le_one (u : ℝ) : clamp u ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem clamp_eq {u : ℝ} (h : u ∈ Icc (0 : ℝ) 1) : clamp u = u := by
  rw [clamp, min_eq_right h.2, max_eq_right h.1]

theorem continuous_clamp : Continuous clamp := by unfold clamp; fun_prop

/-- The graph at the time `u` of the isotopy: `f + u (g − f)`, `u` clamped to `[0, 1]`. -/
def interp (f g : X → ℝ) (u : ℝ) (y : X) : ℝ := f y + clamp u * (g y - f y)

theorem lipschitz_of_strict {f : X → ℝ} {D : Set X}
    (h : ∀ y ∈ D, ∀ y' ∈ D, y ≠ y' → |f y - f y'| < dist y y') : ContinuousOn f D :=
  (LipschitzOnWith.mk_one fun y hy y' hy' => by
    by_cases hn : y = y'
    · subst hn; simp
    · rw [Real.dist_eq]; exact (h y hy y' hy' hn).le).continuousOn

theorem mem_ball_iff {p : ℝ × X} : p ∈ ball c R ↔ p.1 ∈ ball c.1 R ∧ p.2 ∈ ball c.2 R := by
  rw [mem_ball, Prod.dist_eq, max_lt_iff]; rfl

namespace IsReplacement

theorem symm (H : IsReplacement e f g c R a b N) : IsReplacement e g f c R a b N :=
  ⟨H.ball_subset, H.strict_right, H.strict_left, H.isCompact, H.subset,
    fun y hy h => (H.eq_off y hy h).symm, H.lo, H.hi, H.mem_right, H.mem_left⟩

theorem continuousOn_left (H : IsReplacement e f g c R a b N) : ContinuousOn f (ball c.2 R) :=
  lipschitz_of_strict H.strict_left

theorem continuousOn_right (H : IsReplacement e f g c R a b N) : ContinuousOn g (ball c.2 R) :=
  lipschitz_of_strict H.strict_right

/-- Each stage of the isotopy is a replacement: a strict convex combination of strict graphs is
strict. -/
theorem interp (H : IsReplacement e f g c R a b N) (u : ℝ) :
    IsReplacement e f (interp f g u) c R a b N := by
  have h0 := clamp_nonneg u
  have h1 := clamp_le_one u
  refine ⟨H.ball_subset, H.strict_left, fun y hy y' hy' hne => ?_, H.isCompact, H.subset,
    fun y hy h => ?_, H.lo, H.hi, H.mem_left, fun y hy => ?_⟩
  · have e1 : GraphReplace.interp f g u y - GraphReplace.interp f g u y' =
        (f y - f y') + clamp u * ((g y - g y') - (f y - f y')) := by
      simp only [GraphReplace.interp]; ring
    rw [e1]
    exact abs_lt.2 (mem_Ioo_of_convex h0 h1 (abs_lt.1 (H.strict_left y hy y' hy' hne))
      (abs_lt.1 (H.strict_right y hy y' hy' hne)))
  · simp only [GraphReplace.interp, H.eq_off y hy h, sub_self, mul_zero, add_zero]
  · exact mem_Ioo_of_convex h0 h1 (H.mem_left y hy) (H.mem_right y hy)

/-- The base points over which both graphs are in `]a, b[`: open, and it contains `N`. -/
def base (_ : IsReplacement e f g c R a b N) : Set X :=
  {y | y ∈ ball c.2 R ∧ f y ∈ Ioo a b ∧ g y ∈ Ioo a b}

theorem isOpen_base (H : IsReplacement e f g c R a b N) : IsOpen H.base := by
  have h1 := H.continuousOn_left.isOpen_inter_preimage isOpen_ball (isOpen_Ioo (a := a) (b := b))
  have h2 := H.continuousOn_right.isOpen_inter_preimage isOpen_ball (isOpen_Ioo (a := a) (b := b))
  convert h1.inter h2 using 1
  ext y; simp only [base, mem_setOf_eq, mem_inter_iff, mem_preimage]; tauto

theorem subset_base (H : IsReplacement e f g c R a b N) : N ⊆ H.base :=
  fun y hy => ⟨H.subset hy, H.mem_left y hy, H.mem_right y hy⟩

theorem mem_ball_of_mem_Icc (H : IsReplacement e f g c R a b N) {p : ℝ × X} (h : p.1 ∈ Icc a b)
    (hy : p.2 ∈ ball c.2 R) : p ∈ ball c R := by
  refine mem_ball_iff.2 ⟨?_, hy⟩
  rw [mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [H.lo, h.1], by linarith [H.hi, h.2]⟩

theorem box_subset (H : IsReplacement e f g c R a b N) : Icc a b ×ˢ N ⊆ ball c R :=
  fun _ hp => H.mem_ball_of_mem_Icc hp.1 (H.subset hp.2)

theorem isCompact_box (H : IsReplacement e f g c R a b N) : IsCompact (Icc a b ×ˢ N) :=
  isCompact_Icc.prod H.isCompact

/-- The replacement, a homeomorphism of `ℝ × X`. -/
def modelHomeo (H : IsReplacement e f g c R a b N) : ℝ × X ≃ₜ ℝ × X where
  toFun := replaceFun a b N f g
  invFun := replaceFun a b N g f
  left_inv := replaceFun_replaceFun H.mem_left H.mem_right
  right_inv := replaceFun_replaceFun H.mem_right H.mem_left
  continuous_toFun := (continuous_replaceFun (Y := Unit) (G := fun _ => g) H.isCompact.isClosed
    H.isOpen_base H.subset_base (H.continuousOn_left.mono fun _ h => h.1)
    ((H.continuousOn_right.mono fun _ h => h.1).comp continuousOn_snd fun _ h => h.2)
    (fun _ y hy h => H.eq_off y hy.1 h) fun _ h => h.2.1).comp
      ((continuous_const (y := ())).prodMk continuous_id)
  continuous_invFun := (continuous_replaceFun (Y := Unit) (G := fun _ => f) H.isCompact.isClosed
    H.isOpen_base H.subset_base (H.continuousOn_right.mono fun _ h => h.1)
    ((H.continuousOn_left.mono fun _ h => h.1).comp continuousOn_snd fun _ h => h.2)
    (fun _ y hy h => (H.eq_off y hy.1 h).symm) fun _ h => h.2.2).comp
      ((continuous_const (y := ())).prodMk continuous_id)

/-- **The support** of the replacement: the part of the source over `[a, b] × N`. -/
def supp (_ : IsReplacement e f g c R a b N) : Set M := e.symm '' (Icc a b ×ˢ N)

theorem mem_supp_iff (H : IsReplacement e f g c R a b N) {z : M} :
    z ∈ H.supp ↔ z ∈ e.source ∧ (e z).1 ∈ Icc a b ∧ (e z).2 ∈ N := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    have ht := H.ball_subset (H.box_subset hp)
    refine ⟨e.map_target ht, ?_⟩
    rw [e.right_inv ht]; exact hp
  · rintro ⟨hz, h⟩
    exact ⟨e z, h, e.left_inv hz⟩

theorem isCompact_supp (H : IsReplacement e f g c R a b N) : IsCompact H.supp :=
  H.isCompact_box.image_of_continuousOn
    (e.continuousOn_symm.mono (H.box_subset.trans H.ball_subset))

/-- The support is in the part of the source over the ball. -/
theorem supp_subset (H : IsReplacement e f g c R a b N) :
    H.supp ⊆ e.source ∩ e ⁻¹' ball c R := fun _ hz => by
  obtain ⟨h1, h2, h3⟩ := H.mem_supp_iff.1 hz
  exact ⟨h1, H.box_subset ⟨h2, h3⟩⟩

variable [T2Space M]

/-- **The replacement, a homeomorphism of `M`.** -/
def homeo (H : IsReplacement e f g c R a b N) : M ≃ₜ M :=
  conjHomeo e H.modelHomeo H.isCompact_box (H.box_subset.trans H.ball_subset)
    fun _ h => replaceFun_eq_self H.mem_left h

/-- The inverse is the replacement of `g` by `f`. -/
theorem homeo_symm (H : IsReplacement e f g c R a b N) : H.homeo.symm = H.symm.homeo := by
  ext z; rfl

theorem apply_of_notMem (H : IsReplacement e f g c R a b N) {z : M} (hz : z ∉ e.source) :
    H.homeo z = z := conjFun_of_notMem hz

omit [T2Space M] in
theorem replaceFun_mem_target (H : IsReplacement e f g c R a b N) {p : ℝ × X} (hp : p ∈ e.target) :
    replaceFun a b N f g p ∈ e.target := by
  by_cases h : p ∈ Icc a b ×ˢ N
  · refine H.ball_subset (H.box_subset ⟨?_, by rw [replaceFun_snd]; exact h.2⟩)
    rw [replaceFun_of_mem h.2]
    exact bend_mem_Icc (H.mem_left _ h.2) (H.mem_right _ h.2) h.1
  · rwa [replaceFun_eq_self H.mem_left h]

/-- **The formula in the chart.** -/
theorem apply_of_mem (H : IsReplacement e f g c R a b N) {z : M} (hz : z ∈ e.source) :
    H.homeo z ∈ e.source ∧ e (H.homeo z) = replaceFun a b N f g (e z) := by
  have h1 : H.homeo z = e.symm (replaceFun a b N f g (e z)) := conjFun_of_mem hz
  have h2 := H.replaceFun_mem_target (e.map_source hz)
  rw [h1]
  exact ⟨e.map_target h2, e.right_inv h2⟩

theorem homeo_symm_apply (H : IsReplacement e f g c R a b N) {p : ℝ × X} (hp : p ∈ e.target) :
    H.homeo (e.symm p) = e.symm (replaceFun a b N f g p) := by
  have h1 : H.homeo (e.symm p) = e.symm (replaceFun a b N f g (e (e.symm p))) :=
    conjFun_of_mem (e.map_target hp)
  rw [h1, e.right_inv hp]

/-- The replacement is the identity off its support, and more precisely off the part of it over
`{g ≠ f}`. -/
theorem eq_self (H : IsReplacement e f g c R a b N) {z : M}
    (hz : ¬(z ∈ e.source ∧ (e z).1 ∈ Icc a b ∧ (e z).2 ∈ N ∧ g (e z).2 ≠ f (e z).2)) :
    H.homeo z = z := by
  by_cases hs : z ∈ e.source
  swap
  · exact H.apply_of_notMem hs
  obtain ⟨h1, h2⟩ := H.apply_of_mem hs
  refine e.injOn h1 hs (h2.trans ?_)
  by_cases hN : (e z).2 ∈ N
  · by_cases ht : (e z).1 ∈ Icc a b
    · have : g (e z).2 = f (e z).2 := by
        by_contra h; exact hz ⟨hs, ht, hN, h⟩
      rw [replaceFun_of_mem hN, this, bend_same]
    · exact replaceFun_eq_self H.mem_left fun h => ht h.1
  · exact replaceFun_of_notMem hN

theorem eq_self_of_notMem (H : IsReplacement e f g c R a b N) {z : M} (hz : z ∉ H.supp) :
    H.homeo z = z :=
  H.eq_self fun h => hz (H.mem_supp_iff.2 ⟨h.1, h.2.1, h.2.2.1⟩)

/-- **The displacement**: in the chart `h z` is `z` moved by `(g − f) τ`, `0 ≤ τ ≤ 1`; so by at most
`|g − f|`, in the direction of `g − f`. -/
theorem displacement (H : IsReplacement e f g c R a b N) {z : M} (hz : z ∈ e.source) :
    H.homeo z ∈ e.source ∧ (e (H.homeo z)).2 = (e z).2 ∧ (H.homeo z = z ∨
      (e z).2 ∈ N ∧ ∃ τ ∈ Icc (0 : ℝ) 1,
        (e (H.homeo z)).1 = (e z).1 + (g (e z).2 - f (e z).2) * τ) := by
  obtain ⟨h1, h2⟩ := H.apply_of_mem hz
  refine ⟨h1, by rw [h2, replaceFun_snd], ?_⟩
  by_cases hN : (e z).2 ∈ N
  · refine Or.inr ⟨hN, tent a b (f (e z).2) (e z).1, ⟨tent_nonneg _ _ _ _,
      tent_le_one (H.mem_left _ hN) _⟩, ?_⟩
    rw [h2, replaceFun_of_mem hN]; rfl
  · exact Or.inl (H.eq_self fun h => hN h.2.2.1)

theorem abs_displacement_le (H : IsReplacement e f g c R a b N) {z : M} (hz : z ∈ e.source) :
    |(e (H.homeo z)).1 - (e z).1| ≤ |g (e z).2 - f (e z).2| := by
  obtain ⟨-, -, h | ⟨-, τ, h0, h⟩⟩ := H.displacement hz
  · rw [h, sub_self, abs_zero]; exact abs_nonneg _
  · rw [h, add_sub_cancel_left, abs_mul, abs_of_nonneg h0.1]
    exact mul_le_of_le_one_right (abs_nonneg _) h0.2

/-- **The displacement is at most the maximum of `|g − f|`** over `N`. -/
theorem abs_displacement_le_of_forall (H : IsReplacement e f g c R a b N) {ε : ℝ} (h0 : 0 ≤ ε)
    (hε : ∀ y ∈ N, |g y - f y| ≤ ε) {z : M} (hz : z ∈ e.source) :
    |(e (H.homeo z)).1 - (e z).1| ≤ ε := by
  obtain ⟨-, -, h | ⟨hN, -⟩⟩ := H.displacement hz
  · rw [h, sub_self, abs_zero]; exact h0
  · exact (H.abs_displacement_le hz).trans (hε _ hN)

/-! ### The image of a graph and of its two sides -/

/-- **The image, read in the chart**: for `p` in the ball, `h⁻¹(e⁻¹ p)` is `e⁻¹ q`, `q` in the ball
over the same point of the base, on the same side of the graph of `f` as `p` is of the graph of
`g`. -/
theorem exists_preimage (H : IsReplacement e f g c R a b N) {p : ℝ × X} (hp : p ∈ ball c R) :
    ∃ q ∈ ball c R, q.2 = p.2 ∧ H.homeo (e.symm q) = e.symm p ∧
      (q.1 = f q.2 ↔ p.1 = g p.2) ∧ (f q.2 < q.1 ↔ g p.2 < p.1) ∧ (q.1 < f q.2 ↔ p.1 < g p.2) := by
  have hy := (mem_ball_iff.1 hp).2
  refine ⟨replaceFun a b N g f p, ?_, replaceFun_snd _ _ _ _ _ _, ?_, ?_⟩
  · by_cases h : p ∈ Icc a b ×ˢ N
    · refine H.box_subset ⟨?_, by rw [replaceFun_snd]; exact h.2⟩
      rw [replaceFun_of_mem h.2]
      exact bend_mem_Icc (H.mem_right _ h.2) (H.mem_left _ h.2) h.1
    · rwa [replaceFun_eq_self H.mem_right h]
  · rw [H.homeo_symm_apply (H.symm.replaceFun_mem_target (H.ball_subset hp)),
      replaceFun_replaceFun H.mem_right H.mem_left]
  · rw [replaceFun_snd]
    by_cases h : p.2 ∈ N
    · rw [replaceFun_of_mem h]; exact bend_iff (H.mem_right _ h) (H.mem_left _ h) _
    · rw [replaceFun_of_notMem h, H.eq_off _ hy h]; exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- **The graph of `f` goes to the graph of `g`**, on the whole ball. -/
theorem graph_image (H : IsReplacement e f g c R a b N) {S : Set M}
    (hS : ∀ p ∈ ball c R, e.symm p ∈ S ↔ p.1 = f p.2) :
    ∀ p ∈ ball c R, e.symm p ∈ H.homeo '' S ↔ p.1 = g p.2 := fun p hp => by
  obtain ⟨q, hq, -, h1, h2, -⟩ := H.exists_preimage hp
  rw [← h1, H.homeo.injective.mem_set_image, hS q hq, h2]

/-- The image of a set and the set have the same points off the part of the support over `{g ≠ f}`. -/
theorem mem_image_iff (H : IsReplacement e f g c R a b N) (T : Set M) {z : M}
    (hz : ¬(z ∈ e.source ∧ (e z).1 ∈ Icc a b ∧ (e z).2 ∈ N ∧ g (e z).2 ≠ f (e z).2)) :
    z ∈ H.homeo '' T ↔ z ∈ T := by
  conv_lhs => rw [← H.eq_self hz]
  exact H.homeo.injective.mem_set_image

/-! ### The isotopy -/

/-- **The isotopy** from the identity to the replacement: `push u` replaces `f` by `f + u (g − f)`,
`u` clamped to `[0, 1]`. -/
def push (H : IsReplacement e f g c R a b N) (u : ℝ) : M ≃ₜ M := (H.interp u).homeo

theorem push_one (H : IsReplacement e f g c R a b N) : H.push 1 = H.homeo := by
  have : GraphReplace.interp f g 1 = g := by
    funext y; simp [GraphReplace.interp, clamp]
  have key : ∀ g' (h : IsReplacement e f g' c R a b N), g' = g → h.homeo = H.homeo := by
    rintro g' h rfl; rfl
  exact key _ _ this

theorem push_zero (H : IsReplacement e f g c R a b N) (z : M) : H.push 0 z = z :=
  (H.interp 0).eq_self fun h => h.2.2.2 (by simp [GraphReplace.interp, clamp])

theorem push_eq_self (H : IsReplacement e f g c R a b N) (u : ℝ) {z : M} (hz : z ∉ H.supp) :
    H.push u z = z := (H.interp u).eq_self_of_notMem hz

theorem push_apply (H : IsReplacement e f g c R a b N) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {z : M}
    (hz : z ∈ H.supp) : H.push u z ∈ H.supp ∧ e (H.push u z) =
      ((e z).1 + u * ((g (e z).2 - f (e z).2) * tent a b (f (e z).2) (e z).1), (e z).2) := by
  obtain ⟨h1, h2, h3⟩ := H.mem_supp_iff.1 hz
  obtain ⟨k1, k2⟩ := (H.interp u).apply_of_mem h1
  rw [replaceFun_of_mem h3] at k2
  refine ⟨H.mem_supp_iff.2 ⟨k1, ?_⟩, k2.trans (Prod.ext ?_ rfl)⟩
  · have k2' : e (H.push u z) = _ := k2
    rw [k2']
    exact ⟨bend_mem_Icc (H.mem_left _ h3) ((H.interp u).mem_right _ h3) h2, h3⟩
  · simp only [bend, GraphReplace.interp, clamp_eq hu]; ring

/-- **The isotopy is continuous.** -/
theorem continuous_push (H : IsReplacement e f g c R a b N) :
    Continuous fun p : ℝ × M => H.push p.1 p.2 := by
  have hN := H.isCompact.isClosed
  refine continuous_conjFun (F := fun u => replaceFun a b N f (GraphReplace.interp f g u)) ?_
    H.isCompact_box (H.box_subset.trans H.ball_subset)
    (fun u q hq => replaceFun_eq_self H.mem_left hq) fun u q hq => ?_
  · refine continuous_replaceFun hN H.isOpen_base H.subset_base
      (H.continuousOn_left.mono fun _ h => h.1) ?_ (fun u y hy h => (H.interp u).eq_off y hy.1 h)
      fun _ h => h.2.1
    have h1 : ContinuousOn (fun q : ℝ × X => f q.2) (univ ×ˢ H.base) :=
      H.continuousOn_left.comp continuousOn_snd fun _ h => h.2.1
    have h2 : ContinuousOn (fun q : ℝ × X => g q.2) (univ ×ˢ H.base) :=
      H.continuousOn_right.comp continuousOn_snd fun _ h => h.2.1
    exact h1.add ((continuous_clamp.comp continuous_fst).continuousOn.mul (h2.sub h1))
  · rw [replaceFun_of_mem hq.2]
    exact ⟨bend_mem_Icc (H.mem_left _ hq.2) ((H.interp u).mem_right _ hq.2) hq.1, hq.2⟩

/-- **Room**: for a continuous `φ` on `M` and `ε > 0` there is `η > 0`, the same for all the
replacements with the same `a`, `b`, `N` and `|g − f| ≤ η` over `N`, such that the isotopy changes `φ`
by at most `ε`. This is the clause `room` of `GX.SlicePushOffSeq.IsPushRoom`. -/
theorem exists_room {a b : ℝ} {N : Set X} (hN : IsCompact N) (hNt : Icc a b ×ˢ N ⊆ e.target)
    {φ : M → ℝ} (hφ : Continuous φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ {f g : X → ℝ} {c : ℝ × X} {R : ℝ} (H : IsReplacement e f g c R a b N),
      (∀ y ∈ N, |g y - f y| ≤ η) → ∀ u ∈ Icc (0 : ℝ) 1, ∀ z, |φ (H.push u z) - φ z| ≤ ε := by
  have hu := (isCompact_Icc.prod hN).uniformContinuousOn_of_continuous
    (hφ.comp_continuousOn (e.continuousOn_symm.mono hNt))
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
  refine ⟨δ / 2, by positivity, fun {f g c R} H hη u hu z => ?_⟩
  by_cases hz : z ∈ H.supp
  swap
  · rw [H.push_eq_self u hz, sub_self, abs_zero]; exact hε.le
  obtain ⟨k1, k2⟩ := H.push_apply hu hz
  obtain ⟨m1, m2⟩ := H.mem_supp_iff.1 hz
  obtain ⟨n1, n2⟩ := H.mem_supp_iff.1 k1
  have hd : dist (e (H.push u z)) (e z) < δ := by
    have h1 := (H.interp u).abs_displacement_le m1
    have h2 : |GraphReplace.interp f g u (e z).2 - f (e z).2| ≤ δ / 2 := by
      simp only [GraphReplace.interp, add_sub_cancel_left]
      rw [abs_mul, abs_of_nonneg (clamp_nonneg u)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (clamp_le_one u)).trans (hη _ m2.2)
    rw [Prod.dist_eq, k2, dist_self, Real.dist_eq]
    have h3 : |(e (H.push u z)).1 - (e z).1| ≤ δ / 2 := h1.trans h2
    rw [k2] at h3
    exact max_lt (by linarith) hδ
  have := h _ n2 _ m2 hd
  simp only [Function.comp, e.left_inv n1, e.left_inv m1, Real.dist_eq] at this
  exact this.le

end IsReplacement

/-- **The data from the hypotheses of the title**: `f` and `g` strict on the base ball, `g = f` off
a compact `N` in it, both graphs over `N` in the ball. -/
theorem exists_isReplacement (ht : ball c R ⊆ e.target)
    (hf : ∀ y ∈ ball c.2 R, ∀ y' ∈ ball c.2 R, y ≠ y' → |f y - f y'| < dist y y')
    (hg : ∀ y ∈ ball c.2 R, ∀ y' ∈ ball c.2 R, y ≠ y' → |g y - g y'| < dist y y')
    (hN : IsCompact N) (hNs : N ⊆ ball c.2 R) (hoff : ∀ y ∈ ball c.2 R, y ∉ N → g y = f y)
    (hfN : ∀ y ∈ N, (f y, y) ∈ ball c R) (hgN : ∀ y ∈ N, (g y, y) ∈ ball c R) :
    ∃ a b, IsReplacement e f g c R a b N := by
  rcases N.eq_empty_or_nonempty with rfl | hne
  · exact ⟨c.1 - R + 1, c.1 + R - 1, ht, hf, hg, hN, hNs, hoff, by linarith, by linarith,
      fun _ h => h.elim, fun _ h => h.elim⟩
  have hc : ContinuousOn (fun y => max |f y - c.1| |g y - c.1|) N :=
    ContinuousOn.sup ((((lipschitz_of_strict hf).mono hNs).sub continuousOn_const).abs)
      ((((lipschitz_of_strict hg).mono hNs).sub continuousOn_const).abs)
  obtain ⟨y₀, hy₀, hmax⟩ := hN.exists_isMaxOn hne hc
  set m := max |f y₀ - c.1| |g y₀ - c.1| with hm
  have hmR : m < R := max_lt (mem_ball_iff.1 (hfN y₀ hy₀)).1 (mem_ball_iff.1 (hgN y₀ hy₀)).1
  have hle : ∀ y ∈ N, |f y - c.1| ≤ m ∧ |g y - c.1| ≤ m := fun y hy => max_le_iff.1 (hmax hy)
  have key : ∀ v, |v - c.1| ≤ m → v ∈ Ioo (c.1 - (m + R) / 2) (c.1 + (m + R) / 2) := fun v hv => by
    obtain ⟨h1, h2⟩ := abs_le.1 hv
    constructor <;> linarith
  exact ⟨c.1 - (m + R) / 2, c.1 + (m + R) / 2, ht, hf, hg, hN, hNs, hoff, by linarith, by linarith,
    fun y hy => key _ (hle y hy).1, fun y hy => key _ (hle y hy).2⟩

end Data

/-! ## 4. The sides -/

section Sides

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {X : Type} [MetricSpace X] [Causal.GeodesicSpace X] {e : OpenPartialHomeomorph M (ℝ × X)}
  {a₀ : X} {ν : X → ℝ} {w₀ : 𝔼} {f g : X → ℝ} {c : ℝ × X} {R a b : ℝ} {N : Set X} {S P F : Set M}

/-- **The sides over a ball**: where `S` is the graph of `f` on the ball `ball c R` of the target,
`F` is what is above the graph and `P` what is below, over the base points where the graph is in the
ball. Nothing else is asked of `f`. (`GX.SlicePushOff.IsSided.graph_iff` is the case of a ball
centred on a point of `S`.) -/
theorem sides_iff (hs : IsSided C S P F) (hchart : IsStaticChart A e a₀ ν w₀)
    (hC : C.toPrecausality = A.precausality) (ht : ball c R ⊆ e.target)
    (hS : ∀ p ∈ ball c R, e.symm p ∈ S ↔ p.1 = f p.2) {p : ℝ × X} (hp : p ∈ ball c R)
    (hfp : (f p.2, p.2) ∈ ball c R) :
    (e.symm p ∈ S ↔ p.1 = f p.2) ∧ (e.symm p ∈ F ↔ f p.2 < p.1) ∧ (e.symm p ∈ P ↔ p.1 < f p.2) := by
  have k0 := hS p hp
  have h0 : e.symm (f p.2, p.2) ∈ S := (hS _ hfp).2 rfl
  have k1 : f p.2 < p.1 → e.symm p ∈ F := fun h => hs.mem_future_of_lt
    (lt_of_vertical hchart hC p.2 h fun τ hτ => ht (mem_ball_of_between hfp hp hτ)) (Or.inl h0)
  have k2 : p.1 < f p.2 → e.symm p ∈ P := fun h => hs.mem_past_of_lt
    (lt_of_vertical hchart hC p.2 h fun τ hτ => ht (mem_ball_of_between hp hfp hτ)) (Or.inl h0)
  refine ⟨k0, ⟨fun h => ?_, k1⟩, ⟨fun h => ?_, k2⟩⟩
  · rcases lt_trichotomy p.1 (f p.2) with h' | h' | h'
    · exact absurd h (disjoint_left.1 hs.disjoint (k2 h'))
    · exact absurd h (disjoint_left.1 hs.disjoint_future (k0.2 h'))
    · exact h'
  · rcases lt_trichotomy p.1 (f p.2) with h' | h' | h'
    · exact h'
    · exact absurd (k0.2 h') (disjoint_left.1 hs.disjoint_past h)
    · exact absurd (k1 h') (disjoint_left.1 hs.disjoint h)

namespace IsReplacement

/-- The support is in the union of `S` and its sides, so that no hypothesis on it is needed. -/
theorem supp_subset_union (H : IsReplacement e f g c R a b N) (hs : IsSided C S P F)
    (hchart : IsStaticChart A e a₀ ν w₀) (hC : C.toPrecausality = A.precausality)
    (hS : ∀ p ∈ ball c R, e.symm p ∈ S ↔ p.1 = f p.2) : H.supp ⊆ P ∪ S ∪ F := by
  rintro _ ⟨p, hp, rfl⟩
  have hfp : (f p.2, p.2) ∈ ball c R :=
    H.mem_ball_of_mem_Icc (Ioo_subset_Icc_self (H.mem_left _ hp.2)) (H.subset hp.2)
  obtain ⟨h1, h2, h3⟩ := sides_iff hs hchart hC H.ball_subset hS (H.box_subset hp) hfp
  rcases lt_trichotomy p.1 (f p.2) with h | h | h
  · exact Or.inl (Or.inl (h3.2 h))
  · exact Or.inl (Or.inr (h1.2 h))
  · exact Or.inr (h2.2 h)

variable [T2Space M]

/-- **The sides of the new surface**: `h(S)` has the sides `h(P)` and `h(F)`. Of `S` only its sides
and its graph are used: it may be rough. -/
theorem isSided_image (H : IsReplacement e f g c R a b N) (hs : IsSided C S P F)
    (hchart : IsStaticChart A e a₀ ν w₀) (hC : C.toPrecausality = A.precausality)
    (hS : ∀ p ∈ ball c R, e.symm p ∈ S ↔ p.1 = f p.2) :
    IsSided C (H.homeo '' S) (H.homeo '' P) (H.homeo '' F) := by
  have hglue := Causal.Causality.CausallyArcConnectedOn.absolutelyMinimalOn (causallyArcConnected hC)
  set φ := H.homeo with hφ
  have hoff : ∀ z ∉ H.supp, φ z = z := fun z hz => H.eq_self_of_notMem hz
  have hmem : ∀ T : Set M, ∀ z ∉ H.supp, z ∈ φ '' T ↔ z ∈ T := fun T z hz => by
    conv_lhs => rw [← hoff z hz]
    exact φ.injective.mem_set_image
  have hWim : φ '' P ∪ φ '' S ∪ φ '' F = P ∪ S ∪ F := by
    rw [← Set.image_union, ← Set.image_union,
      image_eq_of_eq_self φ (H.supp_subset_union hs hchart hC hS) hoff]
  have hKo : IsOpen H.suppᶜ := H.isCompact_supp.isClosed.isOpen_compl
  let W : Set M := e.source ∩ e ⁻¹' (ball c R ∩ Prod.snd ⁻¹' H.base)
  have hWo : IsOpen W :=
    e.isOpen_inter_preimage (isOpen_ball.inter (H.isOpen_base.preimage continuous_snd))
  -- the sides of the image, read in the chart
  have hside : ∀ w ∈ W, (w ∈ φ '' S ↔ (e w).1 = g (e w).2) ∧ (w ∈ φ '' F ↔ g (e w).2 < (e w).1) ∧
      (w ∈ φ '' P ↔ (e w).1 < g (e w).2) := by
    rintro w ⟨hwe, hwb, hwB⟩
    obtain ⟨q, hq, hq2, hqw, i1, i2, i3⟩ := H.exists_preimage hwb
    rw [e.left_inv hwe] at hqw
    have hfq : (f q.2, q.2) ∈ ball c R := by
      rw [hq2]; exact H.mem_ball_of_mem_Icc (Ioo_subset_Icc_self hwB.2.1) hwB.1
    obtain ⟨j1, j2, j3⟩ := sides_iff hs hchart hC H.ball_subset hS hq hfq
    rw [← hqw, φ.injective.mem_set_image, φ.injective.mem_set_image, φ.injective.mem_set_image, hqw]
    exact ⟨j1.trans i1, j2.trans i2, j3.trans i3⟩
  let 𝒪 : Set (TopologicalSpace.Opens M) := {U | ∀ x y, C.le U x y →
    (x ∈ φ '' S ∪ φ '' F → y = x ∨ y ∈ φ '' F) ∧ (y ∈ φ '' S ∪ φ '' P → x = y ∨ x ∈ φ '' P)}
  have hcov : ∀ x : M, ∃ U ∈ 𝒪, x ∈ U := by
    intro x
    by_cases hxK : x ∈ H.supp
    swap
    · refine ⟨⟨H.suppᶜ, hKo⟩, fun x y hxy => ?_, hxK⟩
      have hx : x ∉ H.supp := C.le_mem_left hxy
      have hy : y ∉ H.supp := C.le_mem_right hxy
      have hxy' := C.le_mono le_top hxy
      constructor
      · intro h
        have : x ∈ S ∪ F := h.imp (hmem S x hx).1 (hmem F x hx).1
        exact (hs.future x y hxy' this).imp_right (hmem F y hy).2
      · intro h
        have : y ∈ S ∪ P := h.imp (hmem S y hy).1 (hmem P y hy).1
        exact (hs.past x y hxy' this).imp_right (hmem P x hx).2
    have hxW : x ∈ W := by
      obtain ⟨h1, h2, h3⟩ := H.mem_supp_iff.1 hxK
      exact ⟨h1, H.box_subset ⟨h2, h3⟩, H.subset_base h3⟩
    refine ⟨⟨W, hWo⟩, fun x y hxy => ?_, hxW⟩
    have hx : x ∈ W := C.le_mem_left hxy
    have hy : y ∈ W := C.le_mem_right hxy
    have hd : dist (e x).2 (e y).2 ≤ (e y).1 - (e x).1 := by
      have hle : C.le (Causal.chartSource e) x y := C.le_mono (fun w (hw : w ∈ W) => hw.1) hxy
      exact Causal.staticLe.dist_le ((hchart.iso C hC _ le_rfl x hx.1 y hy.1).1.1 hle)
    have hkey : y = x ∨ (e x).1 - g (e x).2 < (e y).1 - g (e y).2 := by
      by_cases hn : (e x).2 = (e y).2
      · rw [hn, dist_self] at hd
        rcases hd.eq_or_lt with h' | h'
        · exact Or.inl (e.injOn hy.1 hx.1 (Prod.ext (by linarith) hn.symm))
        · rw [hn]; right; linarith
      · have := H.strict_right _ hx.2.2.1 _ hy.2.2.1 hn
        right; linarith [neg_abs_le (g (e x).2 - g (e y).2)]
    obtain ⟨a1, a2, a3⟩ := hside x hx
    obtain ⟨c1, c2, c3⟩ := hside y hy
    constructor
    · intro h
      refine hkey.imp_right fun hk => c2.2 ?_
      rcases h with h | h
      · linarith [a1.1 h]
      · linarith [a2.1 h]
    · intro h
      refine (hkey.imp_left Eq.symm).imp_right fun hk => a3.2 ?_
      rcases h with h | h
      · linarith [c1.1 h]
      · linarith [c3.1 h]
  refine ⟨φ.isOpenMap _ hs.isOpen_past, φ.isOpenMap _ hs.isOpen_future,
    by rw [hWim]; exact hs.isOpen_union, (disjoint_image_iff φ.injective).2 hs.disjoint_past,
    (disjoint_image_iff φ.injective).2 hs.disjoint_future,
    (disjoint_image_iff φ.injective).2 hs.disjoint, ?_, ?_, ?_, ?_⟩
  · rw [← φ.image_closure]; exact image_mono hs.subset_closure_past
  · rw [← φ.image_closure]; exact image_mono hs.subset_closure_future
  · intro x y hxy hx
    have hch := (hglue 𝒪 (fun x _ => hcov x) ⊤ le_rfl x y).1 hxy
    exact future_of_transGen (fun a b ⟨U, hU, h⟩ => (hU a b (C.le_mono inf_le_right h)).1) hch hx
  · intro x y hxy hy
    have hch := (hglue 𝒪 (fun x _ => hcov x) ⊤ le_rfl x y).1 hxy
    exact future_of_transGen (R := Function.swap _) (fun a b ⟨U, hU, h⟩ =>
      (hU b a (C.le_mono inf_le_right h)).2) (Relation.transGen_swap.2 hch) hy

/-- **The union of the surface and its sides does not change.** -/
theorem image_union (H : IsReplacement e f g c R a b N) (hs : IsSided C S P F)
    (hchart : IsStaticChart A e a₀ ν w₀) (hC : C.toPrecausality = A.precausality)
    (hS : ∀ p ∈ ball c R, e.symm p ∈ S ↔ p.1 = f p.2) :
    H.homeo '' P ∪ H.homeo '' S ∪ H.homeo '' F = P ∪ S ∪ F := by
  rw [← Set.image_union, ← Set.image_union, image_eq_of_eq_self H.homeo
    (H.supp_subset_union hs hchart hC hS) fun z hz => H.eq_self_of_notMem hz]

/-- **The singular set is kept**: the replacement is vertical, and in a static chart the singular
points are a union of vertical lines. -/
theorem mem_sing_iff (H : IsReplacement e f g c R a b N) (hchart : IsStaticChart A e a₀ ν w₀)
    (z : M) : H.homeo z ∈ A.sing ↔ z ∈ A.sing := by
  by_cases hz : z ∈ e.source
  · obtain ⟨h1, h2, -⟩ := H.displacement hz
    exact ⟨hchart.mem_sing _ h1 _ hz h2, hchart.mem_sing _ hz _ h1 h2.symm⟩
  · rw [H.apply_of_notMem hz]

end IsReplacement

end Sides

/-! ## 5. The replacement as a push step -/

section Tracks

variable {M : Type*} [TopologicalSpace M] {X : Type} [MetricSpace X]
  {e : OpenPartialHomeomorph M (ℝ × X)} {f g : X → ℝ} {c : ℝ × X} {R a b : ℝ} {N : Set X} {S : Set M}

namespace IsReplacement

/-- The speed of the isotopy: `|g − f|` over `N`, `0` off the support. -/
def speed (H : IsReplacement e f g c R a b N) (z : M) : ℝ :=
  haveI := Classical.dec (z ∈ H.supp)
  if z ∈ H.supp then |g (e z).2 - f (e z).2| else 0

theorem speed_of_mem (H : IsReplacement e f g c R a b N) {z : M} (hz : z ∈ H.supp) :
    H.speed z = |g (e z).2 - f (e z).2| := by simp only [speed, if_pos hz]

theorem speed_of_notMem (H : IsReplacement e f g c R a b N) {z : M} (hz : z ∉ H.supp) :
    H.speed z = 0 := by simp only [speed, if_neg hz]

theorem speed_nonneg (H : IsReplacement e f g c R a b N) (z : M) : 0 ≤ H.speed z := by
  by_cases hz : z ∈ H.supp
  · rw [H.speed_of_mem hz]; exact abs_nonneg _
  · rw [H.speed_of_notMem hz]

variable [T2Space M]

/-- On `S` the isotopy goes at the speed `g − f`, vertically. -/
theorem push_apply_of_mem (H : IsReplacement e f g c R a b N)
    (hS : ∀ p ∈ ball c R, e.symm p ∈ S ↔ p.1 = f p.2) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {z : M}
    (hzS : z ∈ S) (hz : z ∈ H.supp) : H.push u z ∈ H.supp ∧ (e z).1 = f (e z).2 ∧
      e (H.push u z) = ((e z).1 + u * (g (e z).2 - f (e z).2), (e z).2) := by
  obtain ⟨h1, h2⟩ := H.push_apply hu hz
  obtain ⟨m1, m2⟩ := H.supp_subset hz
  have h3 : (e z).1 = f (e z).2 := (hS _ m2).1 (by rwa [e.left_inv m1])
  refine ⟨h1, h3, ?_⟩
  rw [h2, h3, tent_self (H.mem_left _ (H.mem_supp_iff.1 hz).2.2), mul_one]

theorem continuousOn_speed (H : IsReplacement e f g c R a b N)
    (hS : ∀ p ∈ ball c R, e.symm p ∈ S ↔ p.1 = f p.2) : ContinuousOn H.speed S := by
  intro z hz
  by_cases hK : z ∈ H.supp
  swap
  · refine (continuousAt_const (y := (0 : ℝ)).congr ?_).continuousWithinAt
    filter_upwards [H.isCompact_supp.isClosed.isOpen_compl.mem_nhds hK] with w hw
    exact (H.speed_of_notMem hw).symm
  obtain ⟨h1, h2, h3⟩ := H.mem_supp_iff.1 hK
  have hyB := H.subset h3
  have hc : ContinuousAt (fun w => |g (e w).2 - f (e w).2|) z :=
    (ContinuousAt.comp (f := fun w => (e w).2) (g := fun y => |g y - f y|)
      (((H.continuousOn_right.sub H.continuousOn_left).abs).continuousAt (isOpen_ball.mem_nhds hyB))
      (continuousAt_snd.comp (e.continuousAt h1)))
  refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ (H.speed_of_mem hK)
  have hW : e.source ∩ e ⁻¹' (ball c R ∩ Prod.snd ⁻¹' H.base) ∈ 𝓝 z :=
    (e.isOpen_inter_preimage (isOpen_ball.inter (H.isOpen_base.preimage continuous_snd))).mem_nhds
      ⟨h1, H.box_subset ⟨h2, h3⟩, H.subset_base h3⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hW, self_mem_nhdsWithin] with w hw hwS
  by_cases hwK : w ∈ H.supp
  · exact H.speed_of_mem hwK
  · have hwf : (e w).1 = f (e w).2 := (hS _ hw.2.1).1 (by rwa [e.left_inv hw.1])
    have hwN : (e w).2 ∉ N := fun h =>
      hwK (H.mem_supp_iff.2 ⟨hw.1, by rw [hwf]; exact Ioo_subset_Icc_self hw.2.2.2.1, h⟩)
    rw [H.speed_of_notMem hwK, H.eq_off _ hw.2.2.1 hwN, sub_self, abs_zero]

/-- **The tracks of the points of `S` are disjoint**, and injective in the time where `g ≠ f`. -/
theorem track (H : IsReplacement e f g c R a b N)
    (hS : ∀ p ∈ ball c R, e.symm p ∈ S ↔ p.1 = f p.2) {z z' : M} (hz : z ∈ S) (hz' : z' ∈ S)
    {u u' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1)
    (h : H.push u z = H.push u' z') : z = z' ∧ (u = u' ∨ H.speed z = 0) := by
  by_cases hK : z ∈ H.supp <;> by_cases hK' : z' ∈ H.supp
  · obtain ⟨-, h1, h2⟩ := H.push_apply_of_mem hS hu hz hK
    obtain ⟨-, h1', h2'⟩ := H.push_apply_of_mem hS hu' hz' hK'
    rw [h, h2'] at h2
    have k1 := congrArg Prod.fst h2
    have k2 : (e z').2 = (e z).2 := (Prod.ext_iff.1 h2).2
    obtain rfl : z = z' := e.injOn (H.supp_subset hK).1 (H.supp_subset hK').1
      (Prod.ext (by rw [h1, h1', k2]) k2.symm)
    refine ⟨rfl, ?_⟩
    simp only at k1
    have k3 : (u - u') * (g (e z).2 - f (e z).2) = 0 := by linarith
    rcases mul_eq_zero.1 k3 with q | q
    · exact Or.inl (sub_eq_zero.1 q)
    · right; rw [H.speed_of_mem hK, q, abs_zero]
  · have := (H.push_apply hu hK).1
    rw [h, H.push_eq_self u' hK'] at this
    exact absurd this hK'
  · have := (H.push_apply hu' hK').1
    rw [← h, H.push_eq_self u hK] at this
    exact absurd this hK
  · rw [H.push_eq_self u hK, H.push_eq_self u' hK'] at h
    exact ⟨h, Or.inr (H.speed_of_notMem hK)⟩

theorem push_of_speed_eq_zero (H : IsReplacement e f g c R a b N)
    (hS : ∀ p ∈ ball c R, e.symm p ∈ S ↔ p.1 = f p.2) {z : M} (hz : z ∈ S) (h : H.speed z = 0)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : H.push u z = z := by
  by_cases hK : z ∈ H.supp
  · obtain ⟨h1, -, h2⟩ := H.push_apply_of_mem hS hu hz hK
    rw [H.speed_of_mem hK, abs_eq_zero] at h
    rw [h, mul_zero, add_zero] at h2
    exact e.injOn (H.supp_subset h1).1 (H.supp_subset hK).1 h2
  · exact H.push_eq_self u hK

end IsReplacement

end Tracks

section Step

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {X : Type} [MetricSpace X] [Causal.GeodesicSpace X] {e : OpenPartialHomeomorph M (ℝ × X)}
  {a₀ : X} {ν : X → ℝ} {w₀ : 𝔼} {f g : X → ℝ} {c : ℝ × X} {R a b : ℝ} {N : Set X} {S P F : Set M}
  [T2Space M]

namespace IsReplacement

/-- Of two points of one track the lower is in the chronological past of the other. -/
theorem lt_push_of_lt (H : IsReplacement e f g c R a b N) (hchart : IsStaticChart A e a₀ ν w₀)
    (hC : C.toPrecausality = A.precausality) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) {z : M} (hz : z ∈ H.supp)
    (h : (e (H.push u z)).1 < (e (H.push v z)).1) : C.lt ⊤ (H.push u z) (H.push v z) := by
  obtain ⟨h1, h2⟩ := H.push_apply hu hz
  obtain ⟨k1, k2⟩ := H.push_apply hv hz
  obtain ⟨m1, m2, m3⟩ := H.mem_supp_iff.1 h1
  obtain ⟨n1, n2, -⟩ := H.mem_supp_iff.1 k1
  have hs : (e (H.push u z)).2 = (e (H.push v z)).2 := by rw [h2, k2]
  have := lt_of_vertical hchart hC (e (H.push u z)).2 h fun τ hτ =>
    H.ball_subset (H.mem_ball_of_mem_Icc (p := (τ, _)) ⟨m2.1.trans hτ.1, hτ.2.trans n2.2⟩
      (H.subset m3))
  rw [e.left_inv m1] at this
  rwa [hs, e.left_inv n1] at this

theorem eq_or_lt_push (H : IsReplacement e f g c R a b N) (hchart : IsStaticChart A e a₀ ν w₀)
    (hC : C.toPrecausality = A.precausality) (hle : ∀ y ∈ N, f y ≤ g y) (z : M) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    H.push u z = H.push v z ∨ C.lt ⊤ (H.push u z) (H.push v z) := by
  have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu, huv.le.trans hv⟩
  have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hu.trans huv.le, hv⟩
  by_cases hz : z ∈ H.supp
  swap
  · left; rw [H.push_eq_self u hz, H.push_eq_self v hz]
  obtain ⟨h1, h2⟩ := H.push_apply hu' hz
  obtain ⟨k1, k2⟩ := H.push_apply hv' hz
  have h0 : 0 ≤ (g (e z).2 - f (e z).2) * tent a b (f (e z).2) (e z).1 :=
    mul_nonneg (sub_nonneg.2 (hle _ (H.mem_supp_iff.1 hz).2.2)) (tent_nonneg _ _ _ _)
  rcases h0.eq_or_lt with h0 | h0
  · left
    refine e.injOn (H.supp_subset h1).1 (H.supp_subset k1).1 ?_
    rw [h2, k2, ← h0, mul_zero, mul_zero]
  · refine Or.inr (H.lt_push_of_lt hchart hC hu' hv' hz ?_)
    rw [h2, k2]; simp only; nlinarith

theorem eq_or_gt_push (H : IsReplacement e f g c R a b N) (hchart : IsStaticChart A e a₀ ν w₀)
    (hC : C.toPrecausality = A.precausality) (hle : ∀ y ∈ N, g y ≤ f y) (z : M) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    H.push u z = H.push v z ∨ C.lt ⊤ (H.push v z) (H.push u z) := by
  have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu, huv.le.trans hv⟩
  have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hu.trans huv.le, hv⟩
  by_cases hz : z ∈ H.supp
  swap
  · left; rw [H.push_eq_self u hz, H.push_eq_self v hz]
  obtain ⟨h1, h2⟩ := H.push_apply hu' hz
  obtain ⟨k1, k2⟩ := H.push_apply hv' hz
  have h0 : (g (e z).2 - f (e z).2) * tent a b (f (e z).2) (e z).1 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hle _ (H.mem_supp_iff.1 hz).2.2))
      (tent_nonneg _ _ _ _)
  rcases h0.eq_or_lt with h0 | h0
  · left
    refine e.injOn (H.supp_subset h1).1 (H.supp_subset k1).1 ?_
    rw [h2, k2, h0, mul_zero, mul_zero]
  · refine Or.inr (H.lt_push_of_lt hchart hC hv' hu' hz ?_)
    rw [h2, k2]; simp only; nlinarith

/-- **A replacement upwards is a push step** (`GX.SlicePushOff.IsPushStep`) of amplitude `1`: with
`f ≤ g`, the finite and the infinite compositions of `GX.SlicePushOff.IsPushChain` and
`GX.SlicePushOffSeq.IsPushRoom` apply. `S` may be rough. -/
theorem isPushStep (H : IsReplacement e f g c R a b N) (hs : IsSided C S P F)
    (hchart : IsStaticChart A e a₀ ν w₀) (hC : C.toPrecausality = A.precausality)
    (hS : ∀ p ∈ ball c R, e.symm p ∈ S ↔ p.1 = f p.2) (hle : ∀ y ∈ N, f y ≤ g y) :
    IsPushStep C S P F H.supp 1 H.push H.speed where
  pos := one_pos
  isCompact := H.isCompact_supp
  subset := H.supp_subset_union hs hchart hC hS
  sided := hs
  sided_push := by rw [H.push_one]; exact H.isSided_image hs hchart hC hS
  zero := H.push_zero
  continuous := H.continuous_push
  eq_self u _ hz := H.push_eq_self u hz
  eq_or_lt z _ _ h0 h1 h2 := H.eq_or_lt_push hchart hC hle z h0 h1 h2
  track _ hz _ hz' _ hu _ hu' h := H.track hS hz hz' hu hu' h
  speed_nonneg := H.speed_nonneg
  continuousOn_speed := H.continuousOn_speed hS
  speed_zero _ hz h _ hu := H.push_of_speed_eq_zero hS hz h hu

/-- **A replacement downwards is a push step for the reversed Causality.** -/
theorem isPushStep_dual (H : IsReplacement e f g c R a b N) (hs : IsSided C S P F)
    (hchart : IsStaticChart A e a₀ ν w₀) (hC : C.toPrecausality = A.precausality)
    (hS : ∀ p ∈ ball c R, e.symm p ∈ S ↔ p.1 = f p.2) (hle : ∀ y ∈ N, g y ≤ f y) :
    IsPushStep C.dual S F P H.supp 1 H.push H.speed where
  pos := one_pos
  isCompact := H.isCompact_supp
  subset := fun z hz => by
    have := H.supp_subset_union hs hchart hC hS hz
    simp only [mem_union] at this ⊢; tauto
  sided := hs.dual
  sided_push := by rw [H.push_one]; exact (H.isSided_image hs hchart hC hS).dual
  zero := H.push_zero
  continuous := H.continuous_push
  eq_self u _ hz := H.push_eq_self u hz
  eq_or_lt z _ _ h0 h1 h2 := H.eq_or_gt_push hchart hC hle z h0 h1 h2
  track _ hz _ hz' _ hu _ hu' h := H.track hS hz hz' hu hu' h
  speed_nonneg := H.speed_nonneg
  continuousOn_speed := H.continuousOn_speed hS
  speed_zero _ hz h _ hu := H.push_of_speed_eq_zero hS hz h hu

end IsReplacement

/-- **`(K, γ, ℓ)` is a replacement of `S` upwards** in some static chart: the support, the isotopy and
the speed of an `IsReplacement` with `f ≤ g`, `S` being the graph of `f` on the ball. -/
def IsRaising (A : SingularKStructure (-1) M) (S K : Set M) (γ : ℝ → M ≃ₜ M) (ℓ : M → ℝ) : Prop :=
  ∃ (X : Type) (_ : MetricSpace X) (_ : Causal.GeodesicSpace X)
    (e : OpenPartialHomeomorph M (ℝ × X)) (a₀ : X) (ν : X → ℝ) (w₀ : 𝔼) (f g : X → ℝ) (c : ℝ × X)
    (R a b : ℝ) (N : Set X) (H : IsReplacement e f g c R a b N), IsStaticChart A e a₀ ν w₀ ∧
    (∀ p ∈ ball c R, e.symm p ∈ S ↔ p.1 = f p.2) ∧ (∀ y ∈ N, f y ≤ g y) ∧
    K = H.supp ∧ γ = H.push ∧ ℓ = H.speed

theorem IsRaising.isPushStep {K : Set M} {γ : ℝ → M ≃ₜ M} {ℓ : M → ℝ} (h : IsRaising A S K γ ℓ)
    (hs : IsSided C S P F) (hC : C.toPrecausality = A.precausality) :
    IsPushStep C S P F K 1 γ ℓ := by
  obtain ⟨X, _, _, e, a₀, ν, w₀, f, g, c, R, a, b, N, H, hchart, hS, hle, rfl, rfl, rfl⟩ := h
  exact H.isPushStep hs hchart hC hS hle

/-- **A sequence of replacements upwards is a chain of push steps**: the `k`-th one is made on the
surface already replaced `k` times. Only the first surface has to be given with its sides. -/
theorem isPushChain {K : ℕ → Set M} {γ : ℕ → ℝ → M ≃ₜ M} {ℓ : ℕ → M → ℝ}
    (hs : IsSided C S P F) (hC : C.toPrecausality = A.precausality) {n : ℕ}
    (h : ∀ k < n, IsRaising A (stack γ (fun _ => 1) k '' S) (K k) (γ k) (ℓ k)) :
    IsPushChain C S P F n K (fun _ => 1) γ ℓ := by
  induction n with
  | zero => exact ⟨hs, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ n ih =>
    have hn := ih fun k hk => h k (hk.trans n.lt_succ_self)
    refine ⟨hs, fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
    · exact hn.step k hk'
    · exact (h k hk).isPushStep (hn.sided_stack le_rfl) hC

/-- **An infinite sequence of replacements upwards with room** for an exhaustion function `φ`: then
`GX.SlicePushOffSeq.IsPushRoom.exists_limit` gives the infinite composition and
`GX.SlicePushOffSeq.IsPushSeq.sided` the sides of the limit surface. The clause `hroom` is
`IsReplacement.exists_room`. -/
theorem isPushRoom {K : ℕ → Set M} {γ : ℕ → ℝ → M ≃ₜ M} {ℓ : ℕ → M → ℝ} {φ : M → ℝ}
    (hs : IsSided C S P F) (hC : C.toPrecausality = A.precausality)
    (h : ∀ k, IsRaising A (stack γ (fun _ => 1) k '' S) (K k) (γ k) (ℓ k)) (hφ : Continuous φ)
    (hφc : ∀ c, IsCompact {z | φ z ≤ c}) (hK : ∀ k, ∀ z ∈ K k, (k : ℝ) ≤ φ z)
    (hroom : ∀ k z, ∀ u ∈ Icc (0 : ℝ) 1, |φ (γ k u z) - φ z| ≤ (1 / 2) ^ (k + 1)) :
    SlicePushOffSeq.IsPushRoom C S P F K (fun _ => 1) γ ℓ φ where
  chain _ := isPushChain hs hC fun k _ => h k
  continuous_exh := hφ
  isCompact_exh := hφc
  le_exh := hK
  room := hroom

end Step

/-! ## 6. The clauses of record -/

section Clauses

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {X : Type} [MetricSpace X] [Causal.GeodesicSpace X] {e : OpenPartialHomeomorph M (ℝ × X)}
  {a₀ : X} {ν : X → ℝ} {w₀ : 𝔼} {f g : X → ℝ} {c : ℝ × X} {R a b : ℝ} {N : Set X} {S T : Set M}

/-- **A graph of slope `< 1` at `y` has the clauses of record** at its point over `y`. -/
theorem clausesAt_of_hasSlopeLT (hchart : IsStaticChart A e a₀ ν w₀)
    (hC : C.toPrecausality = A.precausality) {W : Set (ℝ × X)} (hW : IsOpen W) (hWt : W ⊆ e.target)
    (hT : ∀ p ∈ W, e.symm p ∈ T ↔ p.1 = g p.2) {y : X} (hy : (g y, y) ∈ W)
    (h : HasSlopeLT A e ν w₀ g y) : ClausesAt A T (e.symm (g y, y)) := by
  have hz := e.map_target (hWt hy)
  have hez := e.right_inv (hWt hy)
  obtain ⟨⟨g', ρ', hρ', -, hg1, hg2⟩, Q, hQ, hzQ, hQs, hQC⟩ :=
    HasSlopeLT.isGraphAt (z := e.symm (g y, y)) (by rw [hez]; exact h) hz hW hWt
      (by rw [hez]; exact hy) hT
  exact ⟨acausal_edge_of_graph hC (hchart.iso C hC) hz ((hT _ hy).2 rfl) hρ' hg1 hg2, fun _ =>
    ⟨Q, hQ, hzQ, _, hQC, fun w hw => ⟨hw.1.1, hw.2⟩, fun w hw => ⟨hw.1.1, hQs hw.2⟩⟩⟩

/-- **On a strict graph the clauses of record are the `C¹` clause at the regular points**: at a point
over the ball the acausal and the edge clause hold, and nothing else is asked at a singular one. -/
theorem clausesAt_of_strict (hchart : IsStaticChart A e a₀ ν w₀)
    (hC : C.toPrecausality = A.precausality) (ht : ball c R ⊆ e.target)
    (hg : ∀ y ∈ ball c.2 R, ∀ y' ∈ ball c.2 R, y ≠ y' → |g y - g y'| < dist y y')
    (hT : ∀ p ∈ ball c R, e.symm p ∈ T ↔ p.1 = g p.2) {y : X} (hy : (g y, y) ∈ ball c R)
    (hreg : e.symm (g y, y) ∉ A.sing → ∃ Q : Set M, IsOpen Q ∧ e.symm (g y, y) ∈ Q ∧
      ∃ T' : Set M, A.IsSpacelikeC1 T' ∧ (T ∩ A.singᶜ) ∩ Q ⊆ T' ∧ T' ∩ Q ⊆ T ∩ A.singᶜ) :
    ClausesAt A T (e.symm (g y, y)) := by
  have hz := e.map_target (ht hy)
  have hez := e.right_inv (ht hy)
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 isOpen_ball _ hy
  have hb2 : ∀ y' ∈ ball y ρ, y' ∈ ball c.2 R := fun y' hy' => by
    have h1 : (g y, y') ∈ ball (g y, y) ρ := mem_ball_iff.2 ⟨mem_ball_self hρ, hy'⟩
    exact (mem_ball_iff.1 (hb h1)).2
  exact ⟨acausal_edge_of_graph hC (hchart.iso C hC) hz ((hT _ hy).2 rfl) hρ
    (fun p hp => hT p (hb (by rwa [hez] at hp)))
    fun y₁ h₁ y₂ h₂ => hg _ (hb2 _ (by rwa [hez] at h₁)) _ (hb2 _ (by rwa [hez] at h₂)), hreg⟩

namespace IsReplacement

/-- **The closure of the set `{g ≠ f}`** of the base ball. -/
def moved (_ : IsReplacement e f g c R a b N) : Set X := closure {y | y ∈ ball c.2 R ∧ g y ≠ f y}

omit [Causal.GeodesicSpace X] in
theorem moved_subset (H : IsReplacement e f g c R a b N) : H.moved ⊆ N :=
  closure_minimal (fun y hy => by_contra fun h => hy.2 (H.eq_off y hy.1 h)) H.isCompact.isClosed

omit [Causal.GeodesicSpace X] in
/-- `N` may be taken to be the closure of `{g ≠ f}`. -/
theorem sharpen (H : IsReplacement e f g c R a b N) : IsReplacement e f g c R a b H.moved :=
  ⟨H.ball_subset, H.strict_left, H.strict_right, H.isCompact.of_isClosed_subset isClosed_closure
    H.moved_subset, H.moved_subset.trans H.subset, fun y hy h => by
      by_contra hn; exact h (subset_closure ⟨hy, hn⟩), H.lo, H.hi,
    fun y hy => H.mem_left y (H.moved_subset hy), fun y hy => H.mem_right y (H.moved_subset hy)⟩

variable [T2Space M]

omit [Causal.GeodesicSpace X] in
/-- **Off the closed part of the support over the closure of `{g ≠ f}` nothing is changed**: near
such a point the new surface is the old one, so that it has the clauses of record if and only if the
old one has. `S` may be rough. -/
theorem clausesAt_image_iff (H : IsReplacement e f g c R a b N) {z : M} (hz : z ∉ H.sharpen.supp) :
    ClausesAt A (H.homeo '' S) z ↔ ClausesAt A S z := by
  have hO := H.sharpen.isCompact_supp.isClosed.isOpen_compl
  have h : ∀ w ∈ H.sharpen.suppᶜ, w ∈ H.homeo '' S ↔ w ∈ S := fun w hw =>
    H.mem_image_iff S fun k => hw (H.sharpen.mem_supp_iff.2 ⟨k.1, k.2.1,
      subset_closure ⟨H.subset k.2.2.1, k.2.2.2⟩⟩)
  exact ⟨SlicePushOffSeq.clausesAt_congr hO hz fun w hw => (h w hw).symm,
    SlicePushOffSeq.clausesAt_congr hO hz h⟩

omit [Causal.GeodesicSpace X] in
/-- **A point of the new surface** is over the closure of `{g ≠ f}`, on the graph of `g`, or it is a
point of the old one near which nothing is changed. -/
theorem mem_image_cases (H : IsReplacement e f g c R a b N)
    (hS : ∀ p ∈ ball c R, e.symm p ∈ S ↔ p.1 = f p.2) {z : M} (hz : z ∈ H.homeo '' S) :
    (∃ y ∈ H.moved, z = e.symm (g y, y)) ∨ z ∈ S ∧ z ∉ H.sharpen.supp := by
  by_cases hK : z ∈ H.sharpen.supp
  · obtain ⟨p, hp, rfl⟩ := hK
    have h1 := (H.graph_image hS p (H.sharpen.box_subset hp)).1 hz
    exact Or.inl ⟨p.2, hp.2, by rw [← h1]⟩
  · refine Or.inr ⟨(H.mem_image_iff S fun k => hK (H.sharpen.mem_supp_iff.2 ⟨k.1, k.2.1,
      subset_closure ⟨H.subset k.2.2.1, k.2.2.2⟩⟩)).1 hz, hK⟩

omit [Causal.GeodesicSpace X] in
/-- **The new surface is a space-like surface of record** if the old one is and the new one has the
clauses of record at its points over the closure of `{g ≠ f}`. -/
theorem isSpacelikeSurface_image (H : IsReplacement e f g c R a b N)
    (hS : ∀ p ∈ ball c R, e.symm p ∈ S ↔ p.1 = f p.2) (hSs : A.IsSpacelikeSurface S)
    (hcl : ∀ y ∈ H.moved, ClausesAt A (H.homeo '' S) (e.symm (g y, y))) :
    A.IsSpacelikeSurface (H.homeo '' S) := by
  refine isSpacelikeSurface_of_clausesAt (H.homeo.isClosed_image.2 hSs.1) fun z hz => ?_
  rcases H.mem_image_cases hS hz with ⟨y, hy, rfl⟩ | ⟨h1, h2⟩
  · exact hcl y hy
  · exact (H.clausesAt_image_iff h2).2 (SlicePushOffSeq.clausesAt_of_isSpacelikeSurface hSs h1)

end IsReplacement

end Clauses

/-! ## 7. The statement of the target -/

section Main

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {X : Type} [MetricSpace X] [Causal.GeodesicSpace X] {e : OpenPartialHomeomorph M (ℝ × X)}
  {a₀ : X} {ν : X → ℝ} {w₀ : 𝔼} {f g : X → ℝ} {c : ℝ × X} {R : ℝ} {N : Set X} {S P F : Set M}

/-- **Replacing a graph.** `M` Hausdorff, `C` a Causality of record of `A`, `e` a static chart, `S` with
the sides `P`, `F`, on the ball `ball c R` of the target the graph of a strict `f`; `g` strict on the
base ball, `g = f` off the compact `N`, the two graphs over `N` in the ball. There is a homeomorphism `h`
of `M`, the identity off a compact `K` of the source over the ball and over `N`, vertical in `e`, moving
`t` by at most `|g − f|` at the point of the base, so by at most the maximum of `|g − f|`, keeping the
singular set; `h(S)` is the graph of `g` on the ball; it has the sides `h(P)`, `h(F)`, and `P ∪ S ∪ F` is
unchanged; if `S` is a space-like surface of record and `h(S)` has the clauses of record at its points
over the closure of `{g ≠ f}`, then `h(S)` is one. `S` may be rough. The closure is needed:
`exists_corner_replacement`. -/
theorem exists_graph_replace [T2Space M] (hC : C.toPrecausality = A.precausality)
    (hchart : IsStaticChart A e a₀ ν w₀) (hs : IsSided C S P F) (ht : ball c R ⊆ e.target)
    (hS : ∀ p ∈ ball c R, e.symm p ∈ S ↔ p.1 = f p.2)
    (hf : ∀ y ∈ ball c.2 R, ∀ y' ∈ ball c.2 R, y ≠ y' → |f y - f y'| < dist y y')
    (hg : ∀ y ∈ ball c.2 R, ∀ y' ∈ ball c.2 R, y ≠ y' → |g y - g y'| < dist y y')
    (hN : IsCompact N) (hNs : N ⊆ ball c.2 R) (hoff : ∀ y ∈ ball c.2 R, y ∉ N → g y = f y)
    (hfN : ∀ y ∈ N, (f y, y) ∈ ball c R) (hgN : ∀ y ∈ N, (g y, y) ∈ ball c R) :
    ∃ (h : M ≃ₜ M) (K : Set M), IsCompact K ∧ K ⊆ e.source ∩ e ⁻¹' ball c R ∧
      (∀ z ∈ K, (e z).2 ∈ N) ∧ (∀ z ∉ K, h z = z) ∧
      (∀ z ∈ e.source, h z ∈ e.source ∧ (e (h z)).2 = (e z).2 ∧
        |(e (h z)).1 - (e z).1| ≤ |g (e z).2 - f (e z).2|) ∧
      (∀ ε, 0 ≤ ε → (∀ y ∈ N, |g y - f y| ≤ ε) → ∀ z ∈ e.source,
        |(e (h z)).1 - (e z).1| ≤ ε) ∧
      (∀ z, h z ∈ A.sing ↔ z ∈ A.sing) ∧
      (∀ p ∈ ball c R, e.symm p ∈ h '' S ↔ p.1 = g p.2) ∧
      IsSided C (h '' S) (h '' P) (h '' F) ∧ h '' P ∪ h '' S ∪ h '' F = P ∪ S ∪ F ∧
      (A.IsSpacelikeSurface S → (∀ y ∈ closure {y | y ∈ ball c.2 R ∧ g y ≠ f y},
        ClausesAt A (h '' S) (e.symm (g y, y))) → A.IsSpacelikeSurface (h '' S)) := by
  obtain ⟨a, b, H⟩ := exists_isReplacement ht hf hg hN hNs hoff hfN hgN
  refine ⟨H.homeo, H.supp, H.isCompact_supp, H.supp_subset, fun z hz => (H.mem_supp_iff.1 hz).2.2,
    fun z hz => H.eq_self_of_notMem hz, fun z hz => ?_,
    fun ε h0 hε z hz => H.abs_displacement_le_of_forall h0 hε hz, H.mem_sing_iff hchart,
    H.graph_image hS, H.isSided_image hs hchart hC hS, H.image_union hs hchart hC hS,
    fun hSs hcl => H.isSpacelikeSurface_image hS hSs hcl⟩
  obtain ⟨h1, h2, -⟩ := H.displacement hz
  exact ⟨h1, h2, H.abs_displacement_le hz⟩

end Main

/-! ## 8. A chart, `f` and `g` at every point of every space-like surface of record -/

section Bump

/-- A bound at `±s₀` is a bound between. -/
theorem abs_add_mul_lt_of_abs_le {A B d s₀ s : ℝ} (h1 : |A + s₀ * B| < d) (h2 : |A + -s₀ * B| < d)
    (hs : |s| ≤ s₀) : |A + s * B| < d := by
  obtain ⟨k1, k2⟩ := abs_le.1 hs
  rw [abs_lt] at h1 h2 ⊢
  rcases le_total 0 B with hB | hB
  · constructor <;> nlinarith
  · constructor <;> nlinarith

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}

/-- A function of slope `< 1` at `y` is strict near `y`. -/
theorem eventually_strict_of_hasSlopeLT {X : Type} [MetricSpace X]
    {e : OpenPartialHomeomorph M (ℝ × X)} {ν : X → ℝ} {w₀ : 𝔼} {g : X → ℝ} {y : X}
    (h : HasSlopeLT A e ν w₀ g y) :
    ∀ᶠ q : X × X in 𝓝 (y, y), q.1 ≠ q.2 → |g q.1 - g q.2| < dist q.1 q.2 := by
  obtain ⟨Γ, U, i, hsec, hyU, u, N, -, hu, hg⟩ := h
  obtain ⟨h1, h2⟩ := hu _ (hg _ hyU).1
  have hc : ContinuousAt (fun x => (i x).coord) y :=
    hsec.continuousOn.continuousAt (hsec.isOpen.mem_nhds hyU)
  have hc2 : Tendsto (fun q : X × X => ((i q.1).coord, (i q.2).coord)) (𝓝 (y, y))
      (𝓝 ((i y).coord, (i y).coord)) :=
    (hc.comp (f := Prod.fst) (x := (y, y)) continuousAt_fst).prodMk
      (hc.comp (f := Prod.snd) (x := (y, y)) continuousAt_snd)
  have hU : ∀ᶠ q : X × X in 𝓝 (y, y), q.1 ∈ U ∧ q.2 ∈ U :=
    (continuousAt_fst.eventually (hsec.isOpen.mem_nhds hyU)).and
      (continuousAt_snd.eventually (hsec.isOpen.mem_nhds hyU))
  filter_upwards [hc2.eventually (eventually_abs_sub_lt h1 h2), hU] with q hq hqU hne
  rw [(hg _ hqU.1).2, (hg _ hqU.2).2, ← hsec.dist_eq _ hqU.1 _ hqU.2]
  exact hq fun hh => hne (hsec.injOn hqU.1 hqU.2 hh)

/-- **At every point `x` of every space-like surface of record `S`**, line points included, the
hypotheses of `exists_graph_replace` on the chart, `f` and `g` hold with `g = f + rβ`, `β` a bump with
`β = 1` at `x`, for all small `r` of either sign (the sides are not claimed); the clauses of record hold over `N` as well. -/
theorem exists_isReplacement_bump [T2Space M] (hA : A.IsParticleStructure)
    (hS : A.IsSpacelikeSurface S) {x : M} (hxS : x ∈ S) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Causal.GeodesicSpace X)
      (e : OpenPartialHomeomorph M (ℝ × X)) (ν : X → ℝ) (w₀ : 𝔼) (f β : X → ℝ) (ρ a b r₀ : ℝ)
      (N : Set X), x ∈ e.source ∧ IsStaticChart A e (e x).2 ν w₀ ∧ IsGraphAt e S x f ρ ∧
      (e x).2 ∈ N ∧ β (e x).2 = 1 ∧ (∀ y, 0 ≤ β y) ∧ 0 < r₀ ∧ ∀ r, |r| ≤ r₀ →
        IsReplacement e f (fun y => f y + r * β y) (e x) ρ a b N ∧
          ∀ T : Set M, (∀ p ∈ ball (e x) ρ, e.symm p ∈ T ↔ p.1 = f p.2 + r * β p.2) →
            ∀ y ∈ N, ClausesAt A T (e.symm (f y + r * β y, y)) := by
  obtain ⟨X, _, _, _, e, ν, w₀, f, ρ₁, hxe, hchart, hgr, -⟩ := exists_isGraphAt hA hS hxS
  have hC := A.adsParticleCausality_toPrecausality hA
  set y₀ := (e x).2 with hy₀
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds y₀
  obtain ⟨ρ₂, hρ₂, hKb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hK1
  set ρ := min (ρ₁ / 2) ρ₂ with hρ
  have hρ0 : 0 < ρ := lt_min (half_pos hgr.1) hρ₂
  have hρ1 : ρ < ρ₁ := (min_le_left _ _).trans_lt (half_lt_self hgr.1)
  have hcK : IsCompact (closedBall y₀ ρ) :=
    hK.of_isClosed_subset isClosed_closedBall ((closedBall_subset_closedBall (min_le_right _ _)).trans hKb)
  have hcb : closedBall y₀ ρ ⊆ ball y₀ ρ₁ := closedBall_subset_ball hρ1
  have hgρ : IsGraphAt e S x f ρ := ⟨hρ0, (ball_subset_ball hρ1.le).trans hgr.2.1,
    fun p hp => hgr.2.2.1 p (ball_subset_ball hρ1.le hp), fun y hy y' hy' =>
      hgr.2.2.2 y (ball_subset_ball hρ1.le hy) y' (ball_subset_ball hρ1.le hy')⟩
  obtain ⟨η', hη', hsm⟩ := hchart.small ρ hρ0
  set η := η' / 2 with hη
  have hη0 : 0 < η := half_pos hη'
  set β := baseBump ν η with hβ
  have hβc : Continuous β := Real.smoothTransition.continuous.comp
    (continuous_const.sub ((hchart.continuous_rad.pow 2).div_const _))
  set N : Set X := {y | ν y ^ 2 ≤ 2 * η ^ 2} with hN
  have hNb : N ⊆ ball y₀ ρ := fun y hy => hsm y (by
    have h1 : ν y ^ 2 ≤ 2 * η ^ 2 := hy
    have h2 := hchart.rad_nonneg y
    by_contra h3
    push Not at h3
    nlinarith)
  have hNc : IsCompact N := hcK.of_isClosed_subset
    (isClosed_le (hchart.continuous_rad.pow 2) continuous_const) (hNb.trans ball_subset_closedBall)
  have hfc : ContinuousOn f (ball y₀ ρ₁) := lipschitz_of_strict hgr.2.2.2
  have hfb : ∀ y ∈ ball y₀ ρ₁, (f y, y) ∈ ball (e x) ρ₁ := fun y hy => graph_mem_ball hgr hxe hxS hy
  -- the bump is `1` near a point over the line, and the slope is `< 1` elsewhere
  have hslope : ∀ y ∈ ball y₀ ρ₁, ∀ᶠ q : ℝ × X in 𝓝 (0, y), e.symm (f q.2, q.2) ∉ A.sing →
      HasSlopeLT A e ν w₀ (fun x => f x + q.1 * β x) q.2 := by
    intro y hy
    have hyt := hgr.2.1 (hfb y hy)
    have hsec : ∀ y' ∈ ball y₀ ρ₁, e.symm (f y', y') ∉ A.sing →
        ∃ Γ U i, IsSector A e ν w₀ Γ U i ∧ y' ∈ U := fun y' hy' hn => by
      have ht := hgr.2.1 (hfb y' hy')
      have := hchart.sector _ (e.map_target ht) hn
      rwa [e.right_inv ht] at this
    have hpush := fun y' (hy' : y' ∈ ball y₀ ρ₁) hn => hasSlopeLT_push hS.2.2.2 isOpen_ball hgr.2.1
      hgr.2.2.1 (hfb y' hy') (hfc.continuousAt (isOpen_ball.mem_nhds hy')) (hsec y' hy' hn) hη0
    by_cases hν : ν y ^ 2 < η ^ 2
    · have h1 : ∀ᶠ q : ℝ × X in 𝓝 (0, y), q.2 ∈ ball y₀ ρ₁ ∧ ν q.2 ^ 2 < η ^ 2 :=
        (continuousAt_snd (p := ((0 : ℝ), y))).eventually ((isOpen_ball.inter
          (isOpen_lt (hchart.continuous_rad.pow 2) continuous_const)).mem_nhds ⟨hy, hν⟩)
      filter_upwards [h1] with q hq hn using (hpush q.2 hq.1 hn).1 hq.2 q.1
    · have hn : e.symm (f y, y) ∉ A.sing := fun h => hν (by
        have := hchart.snd_eq _ (e.map_target hyt) h
        rw [e.right_inv hyt] at this
        rw [show y = y₀ from this, hchart.rad_centre, zero_pow two_ne_zero]; positivity)
      exact (hpush y hy hn).2.mono fun q hq _ => hq
  -- strictness for all small `r` at once
  have hstrict : ∀ᶠ r : ℝ in 𝓝 0, ∀ q ∈ closedBall y₀ ρ ×ˢ closedBall y₀ ρ, q.1 ≠ q.2 →
      |(f q.1 + r * β q.1) - (f q.2 + r * β q.2)| < dist q.1 q.2 := by
    refine (hcK.prod hcK).eventually_forall_of_forall_eventually ?_
    rintro ⟨y, y'⟩ ⟨hy, hy'⟩
    have hy1 := hcb hy
    have hy1' := hcb hy'
    have hsnd : Tendsto (fun q : ℝ × (X × X) => q.2) (𝓝 (0, (y, y'))) (𝓝 (y, y')) :=
      continuousAt_snd
    by_cases hne : y = y'
    · obtain rfl : y = y' := hne
      obtain ⟨s₀, hs₀, h1, h2⟩ : ∃ s₀ > 0,
          (∀ᶠ q : X × X in 𝓝 (y, y), q.1 ≠ q.2 →
            |(f q.1 + s₀ * β q.1) - (f q.2 + s₀ * β q.2)| < dist q.1 q.2) ∧
          ∀ᶠ q : X × X in 𝓝 (y, y), q.1 ≠ q.2 →
            |(f q.1 + -s₀ * β q.1) - (f q.2 + -s₀ * β q.2)| < dist q.1 q.2 := by
        by_cases hn : e.symm (f y, y) ∈ A.sing
        · have hyt := hgr.2.1 (hfb y hy1)
          have hyy : y = y₀ := by
            have := hchart.snd_eq _ (e.map_target hyt) hn
            rwa [e.right_inv hyt] at this
          have hev : ∀ᶠ x' in 𝓝 y, x' ∈ ball y₀ ρ₁ ∧ β x' = 1 := by
            filter_upwards [isOpen_ball.mem_nhds hy1, (isOpen_lt (hchart.continuous_rad.pow 2)
              continuous_const).mem_nhds (show ν y ^ 2 < η ^ 2 by
                rw [hyy, hchart.rad_centre, zero_pow two_ne_zero]; positivity)] with x' h1 h2
            exact ⟨h1, baseBump_eq_one hη0 (le_of_lt h2)⟩
          have hev2 : ∀ᶠ q : X × X in 𝓝 (y, y), (q.1 ∈ ball y₀ ρ₁ ∧ β q.1 = 1) ∧
              q.2 ∈ ball y₀ ρ₁ ∧ β q.2 = 1 :=
            ((continuousAt_fst (p := (y, y))).eventually hev).and
              ((continuousAt_snd (p := (y, y))).eventually hev)
          refine ⟨1, one_pos, ?_, ?_⟩ <;>
          · filter_upwards [hev2] with q hq hne
            rw [hq.1.2, hq.2.2, add_sub_add_right_eq_sub]
            exact hgr.2.2.2 _ hq.1.1 _ hq.2.1 hne
        · have h1 : ∀ᶠ s : ℝ in 𝓝 0, HasSlopeLT A e ν w₀ (fun x => f x + s * β x) y := by
            have : Tendsto (fun s : ℝ => (s, y)) (𝓝 0) (𝓝 (0, y)) :=
              (continuous_id.prodMk continuous_const).continuousAt
            exact (this.eventually (hslope y hy1)).mono fun s hs => hs hn
          obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
          have h3 : ∀ s : ℝ, |s| = δ / 2 → HasSlopeLT A e ν w₀ (fun x => f x + s * β x) y :=
            fun s hs => h2 (by rw [Real.dist_eq, sub_zero, hs]; linarith)
          exact ⟨δ / 2, half_pos hδ,
            eventually_strict_of_hasSlopeLT (h3 _ (abs_of_pos (half_pos hδ))),
            eventually_strict_of_hasSlopeLT (h3 _ (by rw [abs_neg, abs_of_pos (half_pos hδ)]))⟩
      have hr : ∀ᶠ q : ℝ × (X × X) in 𝓝 (0, (y, y)), |q.1| < s₀ := by
        have : Tendsto (fun q : ℝ × (X × X) => |q.1|) (𝓝 (0, (y, y))) (𝓝 |0|) :=
          (continuous_fst.abs).continuousAt
        rw [abs_zero] at this
        exact this.eventually (gt_mem_nhds hs₀)
      filter_upwards [hr, hsnd.eventually h1, hsnd.eventually h2] with q k0 k1 k2 hq
      have e1 : ∀ s : ℝ, (f q.2.1 + s * β q.2.1) - (f q.2.2 + s * β q.2.2) =
          (f q.2.1 - f q.2.2) + s * (β q.2.1 - β q.2.2) := fun s => by ring
      have k1' := k1 hq
      have k2' := k2 hq
      rw [e1] at k1' k2' ⊢
      exact abs_add_mul_lt_of_abs_le k1' k2' k0.le
    · have hc1 : ContinuousAt (fun q : ℝ × (X × X) => f q.2.1) (0, (y, y')) :=
        ContinuousAt.comp (f := fun q : ℝ × (X × X) => q.2.1)
          (hfc.continuousAt (isOpen_ball.mem_nhds hy1)) (by fun_prop)
      have hc2 : ContinuousAt (fun q : ℝ × (X × X) => f q.2.2) (0, (y, y')) :=
        ContinuousAt.comp (f := fun q : ℝ × (X × X) => q.2.2)
          (hfc.continuousAt (isOpen_ball.mem_nhds hy1')) (by fun_prop)
      have hL : ContinuousAt (fun q : ℝ × (X × X) =>
          |(f q.2.1 + q.1 * β q.2.1) - (f q.2.2 + q.1 * β q.2.2)|) (0, (y, y')) :=
        ((hc1.add (by fun_prop)).sub (hc2.add (by fun_prop))).abs
      have hR : ContinuousAt (fun q : ℝ × (X × X) => dist q.2.1 q.2.2) (0, (y, y')) := by fun_prop
      exact (hL.eventually_lt hR (by
        simpa using hgr.2.2.2 y hy1 y' hy1' hne)).mono fun q hq _ => hq
  -- the slopes for all small `r` at once
  have hslopes : ∀ᶠ r : ℝ in 𝓝 0, ∀ y ∈ closedBall y₀ ρ, e.symm (f y, y) ∉ A.sing →
      HasSlopeLT A e ν w₀ (fun x => f x + r * β x) y :=
    hcK.eventually_forall_of_forall_eventually fun y hy => hslope y (hcb hy)
  -- the values
  obtain ⟨a, b, H₀⟩ := exists_isReplacement (g := f) hgρ.2.1 hgρ.2.2.2 hgρ.2.2.2 hNc hNb
    (fun _ _ _ => rfl) (fun y hy => graph_mem_ball hgρ hxe hxS (hNb hy))
    fun y hy => graph_mem_ball hgρ hxe hxS (hNb hy)
  have hval : ∀ᶠ r : ℝ in 𝓝 0, ∀ y ∈ N, f y + r * β y ∈ Ioo a b := by
    refine hNc.eventually_forall_of_forall_eventually fun y hy => ?_
    have hc1 : ContinuousAt (fun q : ℝ × X => f q.2 + q.1 * β q.2) (0, y) :=
      (ContinuousAt.comp (f := fun q : ℝ × X => q.2)
        (hfc.continuousAt (isOpen_ball.mem_nhds (hcb (ball_subset_closedBall (hNb hy)))))
          continuousAt_snd).add (by fun_prop)
    exact hc1.eventually_mem (isOpen_Ioo.mem_nhds (by simpa using H₀.mem_left y hy))
  obtain ⟨δ, hδ, hall⟩ := Metric.eventually_nhds_iff.1 (hstrict.and (hslopes.and hval))
  refine ⟨X, inferInstance, inferInstance, e, ν, w₀, f, β, ρ, a, b, δ / 2, N, hxe, hchart, hgρ, ?_,
    ?_, fun y => Real.smoothTransition.nonneg _, half_pos hδ, fun r hr => ?_⟩
  · show ν y₀ ^ 2 ≤ 2 * η ^ 2
    rw [hchart.rad_centre, zero_pow two_ne_zero]; positivity
  · exact baseBump_eq_one hη0 (by rw [hchart.rad_centre, zero_pow two_ne_zero]; positivity)
  obtain ⟨h1, h2, h3⟩ := hall (y := r) (by rw [Real.dist_eq, sub_zero]; linarith)
  have hbc := ball_subset_closedBall (x := y₀) (ε := ρ)
  have H : IsReplacement e f (fun y => f y + r * β y) (e x) ρ a b N :=
    ⟨hgρ.2.1, hgρ.2.2.2, fun y hy y' hy' hne => h1 (y, y') ⟨hbc hy, hbc hy'⟩ hne, hNc, hNb,
      fun y _ hyN => by
        have : β y = 0 := baseBump_eq_zero hη0 (le_of_lt (not_le.1 hyN))
        rw [this, mul_zero, add_zero], H₀.lo, H₀.hi, H₀.mem_left, h3⟩
  refine ⟨H, fun T him y hy => ?_⟩
  have hgy : (f y + r * β y, y) ∈ ball (e x) ρ :=
    H.mem_ball_of_mem_Icc (Ioo_subset_Icc_self (h3 y hy)) (hNb hy)
  by_cases hn : e.symm (f y, y) ∈ A.sing
  · refine clausesAt_of_strict (g := fun y => f y + r * β y) hchart hC H.ball_subset H.strict_right
      him hgy fun hn' => absurd (hchart.mem_sing _ (e.map_target (hgρ.2.1 (graph_mem_ball hgρ hxe hxS
        (hNb hy)))) _ (e.map_target (hgρ.2.1 hgy)) ?_ hn) hn'
    rw [e.right_inv (hgρ.2.1 (graph_mem_ball hgρ hxe hxS (hNb hy))), e.right_inv (hgρ.2.1 hgy)]
  · exact clausesAt_of_hasSlopeLT (g := fun y => f y + r * β y) hchart hC isOpen_ball H.ball_subset
      him hgy (h2 y (hbc (hNb hy)) hn)

end Bump

/-! ## 9. An instance on a particle -/

section Instance

/-- **Instance on a slice through a particle**: the static spacetime `ℝ × HypPlaneCone θ` of the
hyperbolic plane with one cone point of angle `θ > 0`, its slice `S₀ = {t = 0}` with the sides
`I^∓(S₀)`, `p = (0, apex)` on the particle: a static chart at `p`, `f` and `g = f + rβ` with all the
hypotheses of `exists_graph_replace`, those of its last clause included, and `g ≠ f` at `p`; and the
conclusion, with `p` moved along the particle. -/
theorem exists_graph_replace_instance (θ : ℝ) [Fact (0 < θ)] :
    let A := (HypPlaneCone.selfConeStructure θ).fuchsK
    let C := Causal.staticCausality (HypPlaneCone θ)
    let S₀ : Set (ℝ × HypPlaneCone θ) := {x | x.1 = 0}
    let p : ℝ × HypPlaneCone θ := (0, HypPlaneCone.apex)
    A.IsParticleStructure ∧ C.toPrecausality = A.precausality ∧ A.IsSpacelikeSurface S₀ ∧
      IsSided C S₀ (C.Iminus ⊤ S₀) (C.Iplus ⊤ S₀) ∧ p ∈ S₀ ∧ p ∈ A.sing ∧
      ∃ (X : Type) (_ : MetricSpace X) (_ : Causal.GeodesicSpace X)
        (e : OpenPartialHomeomorph (ℝ × HypPlaneCone θ) (ℝ × X)) (ν : X → ℝ) (w₀ : 𝔼) (f g : X → ℝ)
        (R : ℝ) (N : Set X), p ∈ e.source ∧ IsStaticChart A e (e p).2 ν w₀ ∧
        ball (e p) R ⊆ e.target ∧ (∀ q ∈ ball (e p) R, e.symm q ∈ S₀ ↔ q.1 = f q.2) ∧
        (∀ y ∈ ball (e p).2 R, ∀ y' ∈ ball (e p).2 R, y ≠ y' → |f y - f y'| < dist y y') ∧
        (∀ y ∈ ball (e p).2 R, ∀ y' ∈ ball (e p).2 R, y ≠ y' → |g y - g y'| < dist y y') ∧
        IsCompact N ∧ N ⊆ ball (e p).2 R ∧ (∀ y ∈ ball (e p).2 R, y ∉ N → g y = f y) ∧
        (∀ y ∈ N, (f y, y) ∈ ball (e p) R) ∧ (∀ y ∈ N, (g y, y) ∈ ball (e p) R) ∧
        (∀ T : Set (ℝ × HypPlaneCone θ), (∀ q ∈ ball (e p) R, e.symm q ∈ T ↔ q.1 = g q.2) →
          ∀ y ∈ closure {y | y ∈ ball (e p).2 R ∧ g y ≠ f y},
            ClausesAt A T (e.symm (g y, y))) ∧
        (∀ y, f y ≤ g y) ∧ g (e p).2 ≠ f (e p).2 ∧
        ∃ h : (ℝ × HypPlaneCone θ) ≃ₜ (ℝ × HypPlaneCone θ), A.IsSpacelikeSurface (h '' S₀) ∧
          IsSided C (h '' S₀) (h '' C.Iminus ⊤ S₀) (h '' C.Iplus ⊤ S₀) ∧ h p ∈ A.sing ∧
          e (h p) = (g (e p).2, (e p).2) ∧ h p ≠ p := by
  intro A C S₀ p
  obtain ⟨-, hA, hS₀, -, -, -, hpS, hps⟩ :=
    SlicePushOffSeq.exists_slicePushOff_of_countable_components_instance θ
  obtain ⟨hC, hSs, -, hac, hach, -⟩ := hS₀
  have hs := isSided_of_isAcausal hA hC hSs hac hach
  obtain ⟨X, _, _, e, ν, w₀, f, β, R, a, b, r₀, N, hpe, hchart, hgr, hpN, hβ, hβ0, hr₀, H⟩ :=
    exists_isReplacement_bump hA hSs hpS
  obtain ⟨H, hcl⟩ := H r₀ (abs_of_pos hr₀).le
  have hbox := fun (y : X) (hy : y ∈ N) (t : ℝ) (ht : t ∈ Ioo a b) =>
    H.mem_ball_of_mem_Icc (p := (t, y)) (Ioo_subset_Icc_self ht) (H.subset hy)
  have hcl' : ∀ T : Set (ℝ × HypPlaneCone θ), (∀ q ∈ ball (e p) R, e.symm q ∈ T ↔
      q.1 = f q.2 + r₀ * β q.2) → ∀ y ∈ closure {y | y ∈ ball (e p).2 R ∧ f y + r₀ * β y ≠ f y},
        ClausesAt A T (e.symm (f y + r₀ * β y, y)) :=
    fun T hT y hy => hcl T hT y (H.moved_subset hy)
  refine ⟨hA, hC, hSs, hs, hpS, hps, X, inferInstance, inferInstance, e, ν, w₀, f,
    fun y => f y + r₀ * β y, R, N, hpe, hchart, hgr.2.1, hgr.2.2.1, hgr.2.2.2, H.strict_right,
    H.isCompact, H.subset, H.eq_off, fun y hy => hbox y hy _ (H.mem_left y hy),
    fun y hy => hbox y hy _ (H.mem_right y hy), hcl',
    fun y => le_add_of_nonneg_right (mul_nonneg hr₀.le (hβ0 y)), ?_, ?_⟩
  · have hβ' : β (e p).2 = 1 := hβ
    simp only [hβ', mul_one]; linarith
  have h1 := H.graph_image hgr.2.2.1
  have h2 : e (H.homeo p) = (f (e p).2 + r₀ * β (e p).2, (e p).2) := by
    have hfp : (e p).1 = f (e p).2 := (hgr.2.2.1 _ (mem_ball_self hgr.1)).1 (by
      rw [e.left_inv hpe]; exact hpS)
    rw [(H.apply_of_mem hpe).2, replaceFun_of_mem hpN, hfp, bend_self (H.mem_left _ hpN)]
  refine ⟨H.homeo, H.isSpacelikeSurface_image hgr.2.2.1 hSs (hcl' _ h1),
    H.isSided_image hs hchart hC hgr.2.2.1, (H.mem_sing_iff hchart p).2 hps, h2, fun h => ?_⟩
  have hfp : (e p).1 = f (e p).2 := (hgr.2.2.1 _ (mem_ball_self hgr.1)).1 (by
    rw [e.left_inv hpe]; exact hpS)
  have hβ' : β (e p).2 = 1 := hβ
  rw [h] at h2
  have h3 := congrArg Prod.fst h2
  simp only [hβ', mul_one] at h3
  linarith

/-- **Instance of `isPushRoom`**: on the same slice, a replacement upwards at `p` followed by trivial
ones, with an exhaustion function: every hypothesis of `isPushRoom` holds, the infinite composition `H`
exists, gives a surface with sides, and moves `p` strictly to its chronological future. -/
theorem exists_isPushRoom_instance (θ : ℝ) [Fact (0 < θ)] :
    let A := (HypPlaneCone.selfConeStructure θ).fuchsK
    let C := Causal.staticCausality (HypPlaneCone θ)
    let S₀ : Set (ℝ × HypPlaneCone θ) := {x | x.1 = 0}
    let p : ℝ × HypPlaneCone θ := (0, HypPlaneCone.apex)
    ∃ (K : ℕ → Set (ℝ × HypPlaneCone θ))
      (γ : ℕ → ℝ → (ℝ × HypPlaneCone θ) ≃ₜ (ℝ × HypPlaneCone θ))
      (ℓ : ℕ → ℝ × HypPlaneCone θ → ℝ) (φ : ℝ × HypPlaneCone θ → ℝ)
      (H : (ℝ × HypPlaneCone θ) ≃ₜ (ℝ × HypPlaneCone θ)),
      (∀ k, IsRaising A (stack γ (fun _ => 1) k '' S₀) (K k) (γ k) (ℓ k)) ∧ Continuous φ ∧
      (∀ c, IsCompact {z | φ z ≤ c}) ∧ (∀ k, ∀ z ∈ K k, (k : ℝ) ≤ φ z) ∧
      (∀ k z, ∀ u ∈ Icc (0 : ℝ) 1, |φ (γ k u z) - φ z| ≤ (1 / 2) ^ (k + 1)) ∧
      SlicePushOffSeq.IsPushSeq C S₀ (C.Iminus ⊤ S₀) (C.Iplus ⊤ S₀) K (fun _ => 1) γ ℓ φ H ∧
      IsSided C (H '' S₀) (H '' C.Iminus ⊤ S₀) (H '' C.Iplus ⊤ S₀) ∧ p ∈ A.sing ∧
      C.lt ⊤ p (H p) := by
  intro A C S₀ p
  obtain ⟨-, hA, hS₀, -, hcc, -, hpS, hps⟩ :=
    SlicePushOffSeq.exists_slicePushOff_of_countable_components_instance θ
  haveI := hcc
  haveI := SlicePushOffSeq.secondCountableTopology_of_isCauchySurfaceFor hA hS₀
  haveI := locallyCompactSpace_of_isParticleStructure hA
  obtain ⟨hC, hSs, -, hac, hach, -⟩ := hS₀
  have hs := isSided_of_isAcausal hA hC hSs hac hach
  obtain ⟨X, _, _, e, ν, w₀, f, β, R, a, b, r₀, N, hpe, hchart, hgr, hpN, hβ, hβ0, hr₀, H⟩ :=
    exists_isReplacement_bump hA hSs hpS
  -- the trivial replacement
  have H₀ : IsReplacement e (fun _ => 0) (fun _ => 0) (0, (e p).2) 0 1 (-1) ∅ :=
    ⟨by simp, by simp, by simp, isCompact_empty, empty_subset _, by simp, by simp, by simp,
      by simp, by simp⟩
  have hsupp₀ : H₀.supp = ∅ := by simp [IsReplacement.supp]
  -- the exhaustion function, for the supports of all the amplitudes at once
  have Hr := fun r hr => (H r hr).1
  set Q : Set (ℝ × HypPlaneCone θ) := e.symm '' (Icc a b ×ˢ N)
  obtain ⟨φ, hφ, hφc, hφK⟩ := SlicePushOffSeq.exists_exhaustion
    (K := fun k : ℕ => if k = 0 then Q else ∅) (fun z => ⟨univ, univ_mem, (finite_singleton 0).subset fun k hk => by
        by_contra hk0
        obtain ⟨w, hw, -⟩ := hk
        have hk1 : ¬ k = 0 := hk0
        simp only [if_neg hk1] at hw
        exact hw⟩)
  have H1 := Hr 0 (by rw [abs_zero]; exact hr₀.le)
  obtain ⟨η, hη, hroom⟩ := IsReplacement.exists_room (e := e) H1.isCompact
    (H1.box_subset.trans H1.ball_subset) hφ (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨m, hm⟩ : ∃ m, ∀ y ∈ N, β y ≤ m := by
    have hβb : ∀ y ∈ N, r₀ * β y ≤ b - a := fun y hy => by
      have h1 := (Hr r₀ (abs_of_pos hr₀).le).mem_right y hy
      have h2 := (Hr r₀ (abs_of_pos hr₀).le).mem_left y hy
      linarith [h1.2, h2.1]
    exact ⟨(b - a) / r₀, fun y hy => (le_div_iff₀ hr₀).2 (by linarith [hβb y hy])⟩
  have hm1 : 1 ≤ m := hβ ▸ hm _ hpN
  set r := min r₀ (η / m) with hr
  have hr0 : 0 < r := lt_min hr₀ (by positivity)
  have H2 := Hr r (by rw [abs_of_pos hr0]; exact min_le_left _ _)
  have hsm : ∀ y ∈ N, |f y + r * β y - f y| ≤ η := fun y hy => by
    rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg hr0.le (hβ0 y))]
    calc r * β y ≤ η / m * m := mul_le_mul (min_le_right _ _) (hm y hy) (hβ0 y) (by positivity)
      _ = η := div_mul_cancel₀ _ (by positivity)
  let K : ℕ → Set (ℝ × HypPlaneCone θ) := fun k => if k = 0 then H2.supp else H₀.supp
  let γ : ℕ → ℝ → (ℝ × HypPlaneCone θ) ≃ₜ (ℝ × HypPlaneCone θ) := fun k =>
    if k = 0 then H2.push else H₀.push
  let ℓ : ℕ → ℝ × HypPlaneCone θ → ℝ := fun k => if k = 0 then H2.speed else H₀.speed
  have hrais : ∀ k, IsRaising A (stack γ (fun _ => 1) k '' S₀) (K k) (γ k) (ℓ k) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [image_stack_zero]
      exact ⟨X, _, _, e, _, ν, w₀, f, _, _, _, _, _, _, H2, hchart, hgr.2.2.1,
        fun y _ => le_add_of_nonneg_right (mul_nonneg hr0.le (hβ0 y)), rfl, rfl, rfl⟩
    · refine ⟨X, _, _, e, _, ν, w₀, _, _, _, _, _, _, _, H₀, hchart, by simp, by simp,
        if_neg hk.ne', if_neg hk.ne', if_neg hk.ne'⟩
  have hle : ∀ k, ∀ z ∈ K k, (k : ℝ) ≤ φ z := fun k z hz => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact hφK 0 z (by rw [if_pos rfl]; exact hz)
    · have h1 : z ∈ H₀.supp := by simpa only [K, if_neg hk.ne'] using hz
      rw [hsupp₀] at h1; exact h1.elim
  have hrm : ∀ k z, ∀ u ∈ Icc (0 : ℝ) 1, |φ (γ k u z) - φ z| ≤ (1 / 2) ^ (k + 1) := fun k z u hu => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [zero_add, pow_one]; exact hroom H2 hsm u hu z
    · have h1 : γ k u z = z := by
        simp only [γ, if_neg hk.ne']
        exact H₀.push_eq_self u (by rw [hsupp₀]; exact notMem_empty _)
      rw [h1, sub_self, abs_zero]; positivity
  have hR := isPushRoom hs hC hrais hφ hφc hle hrm
  obtain ⟨G, hG⟩ := hR.exists_limit
  refine ⟨K, γ, ℓ, φ, G, hrais, hφ, hφc, hle, hrm, hG, hG.sided, hps, hG.lt_limit hpS ⟨0, ?_⟩⟩
  have hfp : (e p).1 = f (e p).2 := (hgr.2.2.1 _ (mem_ball_self hgr.1)).1 (by
    rw [e.left_inv hpe]; exact hpS)
  have hpK : p ∈ H2.supp := H2.mem_supp_iff.2
    ⟨hpe, by rw [hfp]; exact Ioo_subset_Icc_self (H2.mem_left _ hpN), hpN⟩
  have hβ' : β (e p).2 = 1 := hβ
  show H2.speed p ≠ 0
  rw [H2.speed_of_mem hpK, add_sub_cancel_left, hβ', mul_one, abs_of_pos hr0]
  exact hr0.ne'

end Instance

/-! ## 10. The closure is needed in the last clause -/

section Corner

open AdSCover

/-- The global static chart of `ũAdS₃`. -/
def adsChart : OpenPartialHomeomorph (AdSCover 2) (ℝ × AdSHemi 2) :=
  (OpenPartialHomeomorph.refl _).trans adsStaticHomeo.toOpenPartialHomeomorph

theorem adsChart_source : adsChart.source = univ := by simp [adsChart]

theorem adsChart_target : adsChart.target = univ := by simp [adsChart]

theorem adsChart_apply (z : AdSCover 2) : adsChart z = (z.angle, AdSHemi.of z.space) := rfl

theorem adsChart_symm_apply (p : ℝ × AdSHemi 2) : adsChart.symm p = mk p.1 p.2.coord := rfl

theorem isSector_adsChart {U : Set (AdSHemi 2)} (hU : IsOpen U) :
    IsSector adsCoverStructure adsChart (fun y => ‖y.coord - 0‖) 0
      (OpenPartialHomeomorph.refl _) U id :=
  ⟨SingularChartStructure.isIso_refl _, hU, fun _ _ _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ => ⟨trivial, rfl⟩⟩

theorem isStaticChart_adsChart :
    IsStaticChart adsCoverStructure adsChart (AdSHemi.of 0) (fun y => ‖y.coord - 0‖) 0 := by
  have hψ := SingularChartStructure.isIso_refl adsCoverStructure
  refine ⟨fun C hC => ChartIso.trans_isCausalIso (hψ.chartIso hC rfl)
    isCausalIso_adsStaticHomeo,
    fun y _ _ => ⟨_, univ, id, isSector_adsChart isOpen_univ, trivial⟩,
    fun y _ hs => by simp at hs, fun y _ _ _ _ hs => by simp at hs, fun p t₀ t₁ ht _ =>
      isCurve_vertical p.coord ht,
    (AdSHemi.continuous_coord.sub continuous_const).norm, fun _ => norm_nonneg _, by simp,
    fun ε hε => ?_⟩
  have h1 : AdSHemi.coordHomeo '' ball (AdSHemi.of 0 : AdSHemi 2) ε ∈ 𝓝 (0 : 𝔼) :=
    (AdSHemi.coordHomeo.isOpenMap _ isOpen_ball).mem_nhds ⟨AdSHemi.of 0, mem_ball_self hε, rfl⟩
  obtain ⟨η, hη, hsub⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨η, hη, fun y hy => ?_⟩
  obtain ⟨y', hy', hyy⟩ := hsub (show y.coord ∈ ball (0 : 𝔼) η by
    rw [mem_ball, dist_eq_norm]; exact hy)
  rw [← AdSHemi.ext (show y'.coord = y.coord from hyy)]
  exact hy'

/-- The cap `(cos² σ − 1/2)/4`, `σ` the distance to the pole, in the gnomonic coordinate. -/
def cap (w : 𝔼) : ℝ := 1 / 4 * ((1 + ‖w‖ ^ 2)⁻¹ - 1 / 2)

/-- The cap cut at `0`: it has a corner along the circle `|w| = 1`. -/
def corner (y : AdSHemi 2) : ℝ := max 0 (cap y.coord)

theorem cap_eq (y : AdSHemi 2) :
    cap y.coord = 1 / 4 * (Real.cos (dist (AdSHemi.of 0) y) ^ 2 - 1 / 2) := by
  have hr := adsRad_sq y.coord
  have hp := adsRad_pos y.coord
  rw [AdSHemi.dist_eq, cos_adsSphDist, cap, ← hr]
  simp only [space_mk, inner_zero_left, add_zero, adsRad_zero, one_mul, one_div, inv_pow]

theorem abs_cap_sub_le (y y' : AdSHemi 2) : |cap y.coord - cap y'.coord| ≤ dist y y' / 2 := by
  set s := dist (AdSHemi.of 0) y
  set s' := dist (AdSHemi.of 0) y'
  have h1 : |s - s'| ≤ dist y y' := by
    have := abs_dist_sub_le y y' (AdSHemi.of 0)
    rwa [dist_comm y, dist_comm y'] at this
  have h2 : |Real.cos s - Real.cos s'| ≤ |s - s'| := Real.abs_cos_sub_cos_le s s'
  have h3 : |Real.cos s + Real.cos s'| ≤ 2 := by
    have := abs_add_le (Real.cos s) (Real.cos s')
    linarith [Real.abs_cos_le_one s, Real.abs_cos_le_one s']
  have e1 : cap y.coord - cap y'.coord =
      1 / 4 * ((Real.cos s + Real.cos s') * (Real.cos s - Real.cos s')) := by
    rw [cap_eq, cap_eq]; ring
  rw [e1, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have := mul_le_mul h3 (h2.trans h1) (abs_nonneg _) zero_le_two
  linarith

theorem corner_strict (y y' : AdSHemi 2) (h : y ≠ y') : |corner y - corner y'| < dist y y' := by
  have h1 := abs_max_sub_max_le_max 0 (cap y.coord) 0 (cap y'.coord)
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (cap y.coord - cap y'.coord))] at h1
  have := dist_pos.2 h
  exact (h1.trans (abs_cap_sub_le y y')).trans_lt (by linarith)

theorem cap_le (w : 𝔼) : cap w ≤ 1 / 8 := by
  have : (1 + ‖w‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [norm_nonneg w])
  unfold cap; linarith

theorem cap_pos_iff (w : 𝔼) : 0 < cap w ↔ ‖w‖ < 1 := by
  have h0 : 0 < 1 + ‖w‖ ^ 2 := by positivity
  have h1 : 0 < cap w ↔ 1 / 2 < (1 + ‖w‖ ^ 2)⁻¹ := by
    unfold cap; constructor <;> intro h <;> linarith
  rw [h1, one_div, inv_lt_inv₀ two_pos h0]
  constructor
  · intro h; nlinarith [norm_nonneg w]
  · intro h; nlinarith [norm_nonneg w]

theorem hasFDerivAt_cap (w : 𝔼) : HasFDerivAt cap
    ((1 / 4 : ℝ) • (-((1 + ‖w‖ ^ 2) ^ 2)⁻¹ • ((2 : ℕ) • innerSL ℝ w))) w := by
  have h1 : HasFDerivAt (fun w : 𝔼 => 1 + ‖w‖ ^ 2) ((2 : ℕ) • innerSL ℝ w) w :=
    ((hasStrictFDerivAt_norm_sq w).hasFDerivAt).const_add 1
  have h2 := (hasDerivAt_inv (show (1 + ‖w‖ ^ 2 : ℝ) ≠ 0 by positivity)).comp_hasFDerivAt w h1
  exact (h2.sub_const (1 / 2)).const_mul (1 / 4)

theorem contDiff_cap : ContDiff ℝ 1 cap := by
  unfold cap
  exact contDiff_const.mul (((contDiff_const.add (contDiff_norm_sq ℝ)).inv fun w => by
    positivity).sub contDiff_const)

theorem slopeLT_cap (w : 𝔼) : SlopeLT w (fderiv ℝ cap w) := by
  intro v hv
  rw [(hasFDerivAt_cap w).fderiv, adsRad_sq]
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hcs : inner ℝ w v ^ 2 ≤ ‖w‖ ^ 2 * ‖v‖ ^ 2 := by
    have := abs_real_inner_le_norm w v
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  set ι := inner ℝ w v
  set q := ‖w‖ ^ 2 with hq
  have hq0 : 0 ≤ q := by positivity
  have e1 : ((1 / 4 : ℝ) • (-((1 + q) ^ 2)⁻¹ • ((2 : ℕ) • innerSL ℝ w))) v =
      -(1 / 2) * ((1 + q) ^ 2)⁻¹ * ι := by
    simp [ι]; ring
  rw [e1]
  have h0 : 0 < 1 + q := by linarith
  have e2 : (1 + q) * (-(1 / 2) * ((1 + q) ^ 2)⁻¹ * ι) ^ 2 + ι ^ 2 / (1 + q) =
      ι ^ 2 * (1 / 4 + (1 + q) ^ 2) / (1 + q) ^ 3 := by
    field_simp; ring
  rw [e2, div_lt_iff₀ (by positivity)]
  have h2 : 0 < ‖v‖ ^ 2 := by positivity
  have h3 : ι ^ 2 * (1 / 4 + (1 + q) ^ 2) ≤ q * ‖v‖ ^ 2 * (1 / 4 + (1 + q) ^ 2) :=
    mul_le_mul_of_nonneg_right hcs (by positivity)
  refine h3.trans_lt ?_
  have h4 : 0 < (1 + q) ^ 3 - q * (1 / 4 + (1 + q) ^ 2) := by nlinarith
  nlinarith [mul_pos h2 h4]

/-- **The corner is not differentiable** at the points of the circle `|w| = 1`. -/
theorem corner_not_differentiableAt {w : 𝔼} (hw : ‖w‖ = 1) :
    ¬ DifferentiableAt ℝ (fun w => max 0 (cap w)) w := by
  intro h
  have hl : HasDerivAt (fun s : ℝ => s • w) w 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const w
  have h1 : HasDerivAt (fun s : ℝ => max 0 (cap (s • w))) _ 1 :=
    HasFDerivAt.comp_hasDerivAt (l := fun w => max 0 (cap w)) (f := fun s : ℝ => s • w) 1
      (by rw [one_smul]; exact h.hasFDerivAt) hl
  have hcap : ∀ s : ℝ, cap (s • w) = 1 / 4 * ((1 + s ^ 2)⁻¹ - 1 / 2) := fun s => by
    rw [cap, norm_smul, hw, mul_one, Real.norm_eq_abs, sq_abs]
  have hcap1 : cap w = 0 := by rw [cap, hw]; norm_num
  have h2 : HasDerivAt (fun s : ℝ => cap (s • w)) (-(1 / 8)) 1 := by
    simp only [hcap]
    have k1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * 1) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).const_add 1
    have k2 := ((k1.inv (by norm_num)).sub_const (1 / 2)).const_mul (1 / 4)
    exact k2.congr_deriv (by norm_num)
  have h3 := (h1.hasDerivWithinAt (s := Ici 1)).congr (f₁ := fun _ : ℝ => (0 : ℝ)) (fun s hs => by
      have : ¬ 0 < cap (s • w) := fun hp => by
        have := (cap_pos_iff _).1 hp
        rw [norm_smul, hw, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith [mem_Ici.1 hs])] at this
        linarith [mem_Ici.1 hs]
      exact (max_eq_left (not_lt.1 this)).symm) (by simp [hcap1])
  have h4 := (h1.hasDerivWithinAt (s := Icc 0 1)).congr (f₁ := fun s : ℝ => cap (s • w))
    (fun s hs => by
      have : 0 ≤ cap (s • w) := by
        rw [hcap]
        have : (2 : ℝ)⁻¹ ≤ (1 + s ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith [hs.1, hs.2])
        linarith
      exact (max_eq_right this).symm) (by simp [hcap1])
  have k3 := (uniqueDiffOn_Ici (1 : ℝ) 1 self_mem_Ici).eq_deriv _ h3 (hasDerivWithinAt_const _ _ _)
  have k4 := (uniqueDiffOn_Icc (zero_lt_one' ℝ) 1 ⟨zero_le_one, le_rfl⟩).eq_deriv _ h4
    h2.hasDerivWithinAt
  rw [k3] at k4
  norm_num at k4

/-- **The last clause of `exists_graph_replace` fails if the clauses are asked only where `g ≠ f`.** In
`ũAdS₃`, with its global static chart, the slice `θ = 0`, `f = 0` and `g = max(0, (cos² σ − 1/2)/4)`:
all the hypotheses of `exists_graph_replace` hold, every homeomorphism `h` that sends the slice to the
graph of `g` gives a surface with the clauses of record at each of its points where `g ≠ f`, and
`h(S)` is not a space-like surface of record: it has a corner along the edge of `{g ≠ f}`. -/
theorem exists_corner_replacement :
    ∃ (g : AdSHemi 2 → ℝ) (N : Set (AdSHemi 2)) (a b : ℝ),
      IsStaticChart adsCoverStructure adsChart (AdSHemi.of 0) (fun y => ‖y.coord - 0‖) 0 ∧
      IsReplacement adsChart (fun _ => 0) g (0, AdSHemi.of 0) 4 a b N ∧
      adsCoverStructure.IsSpacelikeSurface (adsSlice 0) ∧
      (∀ C : Causal.Causality (AdSCover 2), C.toPrecausality = adsCoverStructure.precausality →
        IsSided C (adsSlice 0) (C.Iminus ⊤ (adsSlice 0)) (C.Iplus ⊤ (adsSlice 0))) ∧
      (∀ p ∈ ball ((0, AdSHemi.of 0) : ℝ × AdSHemi 2) 4, adsChart.symm p ∈ adsSlice 0 ↔ p.1 = 0) ∧
      ∀ h : AdSCover 2 ≃ₜ AdSCover 2, (∀ p ∈ ball ((0, AdSHemi.of 0) : ℝ × AdSHemi 2) 4,
          adsChart.symm p ∈ h '' adsSlice 0 ↔ p.1 = g p.2) →
        (∀ y ∈ ball (AdSHemi.of 0 : AdSHemi 2) 4, g y ≠ 0 →
          ClausesAt adsCoverStructure (h '' adsSlice 0) (adsChart.symm (g y, y))) ∧
        ¬ adsCoverStructure.IsSpacelikeSurface (h '' adsSlice 0) := by
  have hSs := adsCoverStructure_isSpacelikeSurface_adsSlice 0
  have hchart := isStaticChart_adsChart
  have hA := adsCoverStructure_isParticleStructure
  have hC := adsCoverStructure.adsParticleCausality_toPrecausality hA
  have hbase : ∀ y : AdSHemi 2, y ∈ ball (AdSHemi.of 0 : AdSHemi 2) 4 := fun y => by
    rw [mem_ball, AdSHemi.dist_eq]
    exact (adsSphDist_le_pi _ _).trans_lt (by linarith [Real.pi_lt_four])
  have hcor : ∀ y, corner y ∈ Ioo (-1 : ℝ) 1 := fun y =>
    ⟨neg_one_lt_zero.trans_le (le_max_left 0 (cap y.coord)), max_lt one_pos (by linarith [cap_le y.coord])⟩
  have H : IsReplacement adsChart (fun _ => 0) corner (0, AdSHemi.of 0) 4 (-1) 1
      (AdSHemi.coordHomeo ⁻¹' closedBall 0 1) :=
    ⟨by rw [adsChart_target]; exact subset_univ _, fun y _ y' _ hne => by simpa using hne,
      fun y _ y' _ hne => corner_strict y y' hne,
      AdSHemi.coordHomeo.isCompact_preimage.2 (isCompact_closedBall _ _), fun y _ => hbase y,
      fun y _ hy => max_eq_left (not_lt.1 fun hp => hy (by
        have := (cap_pos_iff _).1 hp
        exact mem_closedBall_zero_iff.2 this.le)), by norm_num, by norm_num,
      fun _ _ => by norm_num, fun y _ => hcor y⟩
  refine ⟨corner, _, -1, 1, hchart, H, hSs, fun C hC => ?_, fun p _ => Iff.rfl, fun h hg => ⟨?_, ?_⟩⟩
  · have hle : ∀ x ∈ adsSlice 0, ∀ y ∈ adsSlice 0, C.le ⊤ x y → x = y := fun x hx y hy hxy => by
      have h1 : C.le (Causal.chartSource adsChart) x y :=
        C.le_mono (fun w _ => by
          show w ∈ adsChart.source
          rw [adsChart_source]; trivial) hxy
      have h2 := Causal.staticLe.dist_le ((hchart.iso C hC _ le_rfl x (C.le_mem_left h1) y
        (C.le_mem_right h1)).1.1 h1)
      have hx0 : (adsChart x).1 = 0 := hx
      have hy0 : (adsChart y).1 = 0 := hy
      rw [hx0, hy0, sub_self] at h2
      exact adsChart.injOn (C.le_mem_left h1) (C.le_mem_right h1)
        (Prod.ext (hx0.trans hy0.symm) (dist_le_zero.1 h2))
    refine isSided_of_isAcausal hA hC hSs hle fun x hx y hy hxy => ?_
    obtain rfl := hle x hx y hy (C.le_of_lt hxy)
    have h1 : C.lt (Causal.chartSource adsChart) x x :=
      C.lt_mono (fun w _ => by
        show w ∈ adsChart.source
        rw [adsChart_source]; trivial) hxy
    have h2 := (hchart.iso C hC _ le_rfl x (C.lt_mem_left h1) x (C.lt_mem_right h1)).2.1 h1
    exact absurd (Causal.staticLt.dist_lt h2) (by simp)
  · intro y hy hne
    have hpos : 0 < cap y.coord := by
      by_contra h0; exact hne (max_eq_left (not_lt.1 h0))
    have hUo : IsOpen {y : AdSHemi 2 | 0 < cap y.coord} :=
      isOpen_lt continuous_const (contDiff_cap.continuous.comp AdSHemi.continuous_coord)
    refine clausesAt_of_hasSlopeLT hchart hC isOpen_ball H.ball_subset hg
      (mem_ball_iff.2 ⟨?_, hy⟩) ⟨_, _, id, isSector_adsChart hUo, hpos, cap, univ, isOpen_univ,
        fun w _ => ⟨contDiff_cap.contDiffAt, slopeLT_cap w⟩, fun y' hy' =>
          ⟨trivial, max_eq_right (le_of_lt hy')⟩⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [(hcor y).1], by linarith [(hcor y).2]⟩
  · intro hT
    obtain ⟨w, hw⟩ : ∃ w : 𝔼, ‖w‖ = 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    have hb : ∀ y : AdSHemi 2, (corner y, y) ∈ ball ((0, AdSHemi.of 0) : ℝ × AdSHemi 2) 4 := fun y =>
      H.mem_ball_of_mem_Icc (Ioo_subset_Icc_self (hcor y)) (hbase y)
    set y₀ : AdSHemi 2 := AdSHemi.of w
    set z := adsChart.symm (corner y₀, y₀) with hz
    have hzT : z ∈ h '' adsSlice 0 := (hg _ (hb y₀)).2 rfl
    obtain ⟨u, n, P, -, hu, hP, hzP, -, hPS⟩ := exists_sector_graph (isSector_adsChart isOpen_univ)
      hT.2.2.2 (by rw [adsChart_source]; trivial) trivial hzT
    have hzP' : (corner y₀, y₀) ∈ P := hzP
    have hcont : Continuous fun w : 𝔼 => ((corner (AdSHemi.of w), AdSHemi.of w) : ℝ × AdSHemi 2) :=
      (continuous_const.max contDiff_cap.continuous).prodMk AdSHemi.continuous_of
    have hev : (fun w => max 0 (cap w)) =ᶠ[𝓝 w] u := by
      filter_upwards [(hP.preimage hcont).mem_nhds hzP'] with w' hw'
      exact (hPS _ hw').2.2.1 ((hg _ (hb _)).2 rfl)
    exact corner_not_differentiableAt hw
      (((hu _ (hPS _ hzP').2.1).1.differentiableAt one_ne_zero).congr_of_eventuallyEq hev)

end Corner

end GX.GraphReplace
