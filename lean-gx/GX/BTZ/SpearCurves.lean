import GX.BTZ.BluntSpear

/-!
# btz § 2.1: a causal curve and a spacelike graph in a spear of `𝔼₀` (Lemmas 2.9, 2.10, Corollary 2.11, as printed)

Target `T-btz-e0-spear-curves`. Paper `btz`, `papers/btz/legacy/labeled/BTZ_1.tex`.

* **`btzlem:intersect_number_compact`** — `BTZ_1.tex:885` — `GX.E0SpearCurves.intersect_number_compact`
* **`btzlem:intersect_number_complete`** — `BTZ_1.tex:897` — `GX.E0SpearCurves.intersect_number_complete`
* **`btzcor:intersect`** — `BTZ_1.tex:910` — `GX.E0SpearCurves.cor_intersect_printed`

> Let $\S := \{\r\leq R\}\cap J^+(p)$ be a spear neighborhood in $\mass{0}$, let $\Sigma$ be a
> spacelike surface in $\S$ and let $c$ be a future causal curve in $\S$ which is a closed subset of
> $\S$ and whose restriction to the interior $\mathrm{Int}(\S)$ of $\S$ is non empty and
> inextendible. Assume $\Sigma$ si the graph of some function $\tau_\Sigma:\mathbb D_R\rightarrow
> \R$ in the shaft of $\S$. Then the cardinal of the intersection $c\cap \Sigma$ depends only on the
> position of $\sup(c)\in \S\cup\{+\infty\}$ relative to the circle $\C:=\Sigma\cap \partial \S$:
> $|c\cap\Sigma|= 1$ if $\sup(c) \in J^+(\C)\cup\{+\infty\}$, $0$ otherwise. (l.886–894)
>
> Let $\S^* := \{0<\r\leq R\}\cap J^+(p)$ be a blunt spear neighborhood in $\mass{0}$ […] Assume
> $\Sigma^*$ is the graph of some function $\tau_{\Sigma^*}:\mathbb D^*_R\rightarrow \R$ in the
> shaft of $\S^*$ such that $\lim_{(\r,\theta)\rightarrow 0}\tau(\r,\theta)=+\infty$. […] (l.898–906)
>
> Under the hypotheses of Lemmas \ref{lem:intersect_number_compact} and
> \ref{lem:intersect_number_complete}; if $\reg(c)=c^*$, $\reg(\S)=\S^*$ and $\C=\C^*$ then
> $|c\cap \Sigma| = |c^*\cap\Sigma^*|$. (l.910–912)

## Proof

`τ` and `r` increase along `≼` and `dist ≤ 3 Δτ`, so an end where `τ` is bounded is a limit, which is
on the curve because the curve is closed in `S`, and is not in `Int(S)` because the restriction to
`Int(S)` is inextendible: the past end is on the head with `r < R`, or on the axis for a blunt spear
(`IsSpearCurve.past`); the future end is `+∞` or a greatest point on `r = R` (`IsSpearCurve.future`).
The head is strictly below a graph that lies in the spear (`IsSpearGraph.head_below`). The height
above the graph increases strictly along `≼` (`height_lt_of_le_piecewise`, and
`isSpacelikeDiscGraph_of_piecewise` with the axis): along a straight segment of the development, near
each time it is one of finitely many functions with a positive derivative. The count is then the
intermediate value theorem; no intersection number is used.

## Hypothesis checklist

| paper | here |
|---|---|
| `S = {r ≤ R} ∩ J⁺(p)`, `S* = {0 < r ≤ R} ∩ J⁺(p)`, in `𝔼₀` | ✓ `spear v R`, `bspear v R`, `p = (v, 0)` (`E0Spear.spear_eq_Jplus_inter`), `R > 0` |
| `Σ` a spacelike surface (l.886, l.898), graph of `τ_Σ` over `𝔻_R` (`𝔻_R*`); piecewise smooth is said at l.707, l.749 | ✓ under a weaker hypothesis: `IsPiecewiseSpacelikeGraph`: closed pieces, locally finite for `r > 0`, a differentiable function on each, with spacelike tangent vectors at each point of the piece, edges included (`isPiecewiseSpacelikeGraph_iff_tangent`) |
| `Σ` a surface over the whole disc | ✓ `τ_Σ` continuous on the disc, centre included (`ContinuousOn (height g) {r ≤ R}`); nothing else is asked at the centre |
| `Σ ⊆ S` | ✓ |
| « in the shaft of `S` » | ✓ not asked. At l.617 the shaft is a part of `r = R`, which contains no graph over the disc; read as `τ > v + R/2` (DEC-116 (c)), it gives `Σ ⊆ S`, which is asked |
| `lim τ_{Σ*} = +∞` at the centre | ✓ |
| `c` a future causal curve in `S` (l.217, locally increasing) | ✓ `Causal.Causality.CausalCurveIn`; constant stretches are allowed |
| `c` a closed subset of `S` | ✓ |
| its restriction to `Int(S)` is not empty and inextendible | ✓ `Causal.Causality.Inextensible` in the open set `Int(S)`; the same as to have no end point in `Int(S)` (`inextensible_iff_no_end`) |
| `sup(c) ∈ S ∪ {+∞}` | ✓ `IsSup`: `+∞` if `lim τ∘c = +∞` (l.916), or the least upper bound in `S`; it exists and is unique (first part of the conclusions) |
| `C = Σ ∩ ∂S`, `J⁺(C)` | ✓ with the topological frontier and `J⁺` of `𝔼₀` |
| cardinal | ✓ `Set.encard` |
| `reg(c) = c*`, `reg(S) = S*`, `C = C*` | ✓ equalities of sets; `c` and `c*` have their own parameters |

The forms `intersect_number_compact_last`, `intersect_number_complete_last`, `cor_intersect_last` say
the same with `sup(c)` the last parameter. They are for curves without constant stretches
(`IsPrintedCurve`): with a parameter in place of the point they are false for a curve that stops
on the shaft and stays there.

Instance: `crease_counts`, graphs with a crease on `r = 1/2` (`creaseDisc_crease`,
`creaseCusp_crease`) and a curve that goes up the axis, leaves it, and goes to `+∞`: all the
hypotheses of the three statements at once, both counts `1`. `slant_count`: a curve that ends on the
shaft below `C`, count `0`.

## SCOPE

`𝔼₀` and its spears, as printed. Only `δ > 0` with edges included is treated: with `δ > 0` only inside
the pieces the lemmas are false. By hand: `τ_Σ = r/2 − rθ²/4` for `−π ≤ θ ≤ π` has `δ = θ²/4`, and
the curve that goes up the axis to `τ = 0`, then along `θ = 0`, `τ = r/2` to `r = R`, has a segment
in the graph. A piece at whose edge `τ_Σ` has no derivative (an infinite slope) is not covered.
`IsPiecewiseSpacelikeGraph` is this file's own; the one of the target T-btz-e0-graph-complete, with
functions that are `C¹` near each piece, implies it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace GX

open Set Filter Topology Function TopologicalSpace
open scoped Real

namespace E0SpearCurves

open E0 E0Spear E0BluntSpear E0Surgery

/-! ### §1 Piecewise spacelike graphs: the height increases along `≼` -/

section Pieces

/-- A spacelike graph, piecewise smooth, over a region `D` of the half-plane `(r, θ)`
(l.749–754): `g` is `2π`-periodic in `θ`; closed pieces `K i`, locally finite on `D`, cover `D`; on
`K i ∩ D` the function `g` is a function `f i` which is differentiable at each point of `K i ∩ D`
(edges included), with `δ > 0` there. A piecewise `C¹` or smooth graph is one; no continuity of
the derivatives is asked. -/
structure IsPiecewiseSpacelikeGraph (g : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) : Prop where
  periodic : ∀ r θ, g (r, θ + 2 * π) = g (r, θ)
  pieces : ∃ (ι : Type) (K : ι → Set (ℝ × ℝ)) (f : ι → ℝ × ℝ → ℝ),
    (∀ i, IsClosed (K i)) ∧ (D ⊆ ⋃ i, K i) ∧
    (∀ p ∈ D, ∃ U ∈ 𝓝 p, {i | (K i ∩ U).Nonempty}.Finite) ∧
    ∀ i, ∀ p ∈ K i ∩ D, g p = f i p ∧ ∃ L : ℝ × ℝ →L[ℝ] ℝ,
      HasFDerivAt (f i) L p ∧ 0 < spacelikeDelta (L (1, 0)) (L (0, 1)) p.1

/-- The condition on each piece says that every tangent vector of the piece is spacelike (l.227),
by Lemma 2.7. -/
theorem isPiecewiseSpacelikeGraph_iff_tangent {g : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hD : ∀ p ∈ D, 0 < p.1) :
    IsPiecewiseSpacelikeGraph g D ↔ (∀ r θ, g (r, θ + 2 * π) = g (r, θ)) ∧
      ∃ (ι : Type) (K : ι → Set (ℝ × ℝ)) (f : ι → ℝ × ℝ → ℝ),
        (∀ i, IsClosed (K i)) ∧ (D ⊆ ⋃ i, K i) ∧
        (∀ p ∈ D, ∃ U ∈ 𝓝 p, {i | (K i ∩ U).Nonempty}.Finite) ∧
        ∀ i, ∀ p ∈ K i ∩ D, g p = f i p ∧ DifferentiableAt ℝ (f i) p ∧
          ∀ v : ℝ × ℝ, v ≠ 0 → 0 < Causal.Flat.minkQ
            (fderiv ℝ btzPaperDev (graphMap (f i) p) (fderiv ℝ (graphMap (f i)) p v)) := by
  constructor
  · rintro ⟨hp, ι, K, f, h1, h2, h3, h4⟩
    refine ⟨hp, ι, K, f, h1, h2, h3, fun i p hpi => ⟨(h4 i p hpi).1, ?_⟩⟩
    obtain ⟨-, L, hL, hδ⟩ := h4 i p hpi
    exact ⟨hL.differentiableAt, (lem_surface_causal hL (hD p hpi.2)).2 hδ⟩
  · rintro ⟨hp, ι, K, f, h1, h2, h3, h4⟩
    refine ⟨hp, ι, K, f, h1, h2, h3, fun i p hpi => ⟨(h4 i p hpi).1, ?_⟩⟩
    obtain ⟨-, hd, ht⟩ := h4 i p hpi
    exact ⟨_, hd.hasFDerivAt, (lem_surface_causal hd.hasFDerivAt (hD p hpi.2)).1 ht⟩

/-- A differentiable spacelike graph is a piecewise spacelike graph (one piece). -/
theorem isPiecewiseSpacelikeGraph_of_isSpacelikeGraph {g : ℝ × ℝ → ℝ} {R : ℝ}
    (hg : IsSpacelikeGraph g R) : IsPiecewiseSpacelikeGraph g (stripSet R) :=
  ⟨hg.periodic, Unit, fun _ => univ, fun _ => g, fun _ => isClosed_univ,
    fun _ _ => mem_iUnion.2 ⟨(), trivial⟩, fun _ _ => ⟨univ, univ_mem, toFinite _⟩,
    fun _ p hp => ⟨rfl, hg.deriv p hp.2.1 hp.2.2⟩⟩

variable {g : ℝ × ℝ → ℝ} {R : ℝ}

/-- Near a point of `D`, the function is one of finitely many pieces, all through the point. -/
theorem IsPiecewiseSpacelikeGraph.local {D : Set (ℝ × ℝ)} (hg : IsPiecewiseSpacelikeGraph g D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    ∃ F : Set (ℝ × ℝ → ℝ), F.Finite ∧
      (∀ f ∈ F, f p = g p ∧ ∃ L : ℝ × ℝ →L[ℝ] ℝ,
        HasFDerivAt f L p ∧ 0 < spacelikeDelta (L (1, 0)) (L (0, 1)) p.1) ∧
      ∀ᶠ q in 𝓝 p, q ∈ D → ∃ f ∈ F, g q = f q := by
  obtain ⟨-, ι, K, f, h1, h2, h3, h4⟩ := hg
  obtain ⟨U, hU, hfin⟩ := h3 p hp
  refine ⟨f '' {i | (K i ∩ U).Nonempty ∧ p ∈ K i}, (hfin.subset fun i hi => hi.1).image f, ?_, ?_⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨(h4 i p ⟨hi.2, hp⟩).1.symm, (h4 i p ⟨hi.2, hp⟩).2⟩
  · have hev : ∀ᶠ q in 𝓝 p, ∀ i ∈ {i | (K i ∩ U).Nonempty}, p ∉ K i → q ∉ K i := by
      refine (hfin.eventually_all).2 fun i _ => ?_
      by_cases hpi : p ∈ K i
      · exact Eventually.of_forall fun q h => absurd hpi h
      · filter_upwards [(h1 i).isOpen_compl.mem_nhds hpi] with q hq _ using hq
    filter_upwards [hev, hU] with q hq hqU hqD
    obtain ⟨i, hi⟩ := mem_iUnion.1 (h2 hqD)
    have hiU : (K i ∩ U).Nonempty := ⟨q, hi, hqU⟩
    have hpi : p ∈ K i := by
      by_contra h; exact hq i hiU h hi
    exact ⟨f i, ⟨i, ⟨hiU, hpi⟩, rfl⟩, (h4 i q ⟨hi, hqD⟩).1⟩

/-- A piecewise spacelike graph is continuous. -/
theorem IsPiecewiseSpacelikeGraph.continuousOn {D : Set (ℝ × ℝ)}
    (hg : IsPiecewiseSpacelikeGraph g D) : ContinuousOn g D := by
  intro p hp N hN
  obtain ⟨F, hF, h1, h2⟩ := hg.local hp
  have h3 : ∀ᶠ q in 𝓝 p, ∀ f ∈ F, f q ∈ N := by
    refine (hF.eventually_all).2 fun f hf => ?_
    obtain ⟨e, L, hL, -⟩ := h1 f hf
    exact hL.continuousAt (by rw [e]; exact hN)
  rw [mem_map, mem_nhdsWithin_iff_eventually]
  filter_upwards [h2, h3] with q hq hq' hqD
  obtain ⟨f, hf, e⟩ := hq hqD
  show g q ∈ N
  rw [e]; exact hq' f hf

/-- `GX.E0Surgery.hasDerivAt_segHeight_pos` at one point: along a future causal straight segment
of the development, the height above `f` has a positive derivative where `f` is differentiable
with `δ > 0`. -/
theorem hasDerivAt_segHeight_pos_at {f : ℝ × ℝ → ℝ} {a₀ b₀ c₀ A B C s : ℝ}
    {L : ℝ × ℝ →L[ℝ] ℝ} (hL : HasFDerivAt f L (b₀ + s * B, -(c₀ + s * C) / (b₀ + s * B)))
    (hδ : 0 < spacelikeDelta (L (1, 0)) (L (0, 1)) (b₀ + s * B))
    (hb : 0 < b₀ + s * B) (hB : 0 ≤ B) (hA : 0 ≤ A) (hC : C ^ 2 ≤ A * B)
    (hV : ¬(A = 0 ∧ B = 0 ∧ C = 0)) :
    ∃ e, HasDerivAt (segHeight f a₀ b₀ c₀ A B C) e s ∧ 0 < e := by
  set b := b₀ + s * B with hbdef
  set c := c₀ + s * C with hcdef
  set θ := -c / b with hθdef
  set w := (c * B - C * b) / b ^ 2 with hwdef
  have hbf : HasDerivAt (fun s => b₀ + s * B) B s := by
    simpa using ((hasDerivAt_id s).mul_const B).const_add b₀
  have hcf : HasDerivAt (fun s => c₀ + s * C) C s := by
    simpa using ((hasDerivAt_id s).mul_const C).const_add c₀
  have haf : HasDerivAt (fun s => a₀ + s * A) A s := by
    simpa using ((hasDerivAt_id s).mul_const A).const_add a₀
  have hθf : HasDerivAt (fun s => -(c₀ + s * C) / (b₀ + s * B)) w s := by
    refine (hcf.neg.div hbf hb.ne').congr_deriv ?_
    simp only [Pi.neg_apply, hwdef, hcdef, hbdef]
    ring
  have hτf : HasDerivAt (fun s => (a₀ + s * A - (b₀ + s * B) * (-(c₀ + s * C) / (b₀ + s * B)) ^ 2 +
      (b₀ + s * B)) / 2) ((A - (B * θ ^ 2 + b * (2 * θ * w)) + B) / 2) s := by
    refine (((haf.sub (hbf.mul (hθf.pow 2))).add hbf).div_const 2).congr_deriv ?_
    simp only [Pi.pow_apply, hθdef, hbdef, hcdef]
    push_cast
    ring
  have hgf : HasDerivAt (fun s => f (b₀ + s * B, -(c₀ + s * C) / (b₀ + s * B))) (L (B, w)) s :=
    hL.comp_hasDerivAt s (hbf.prodMk hθf)
  refine ⟨_, hτf.sub hgf, ?_⟩
  rw [clm_apply_pair]
  set gr := L (1, 0)
  set gθ := L (0, 1)
  have hcb : c = -(b * θ) := by rw [hθdef]; field_simp
  have hkey : 2 * B * ((A - (B * θ ^ 2 + b * (2 * θ * w)) + B) / 2 - (B * gr + w * gθ)) =
      (A * B - C ^ 2) + graphQuad gr gθ b B w := by
    have hw : b * w = c * B / b - C := by rw [hwdef]; field_simp
    have hC' : C = -(B * θ + b * w) := by rw [hw, hcb]; field_simp; ring
    unfold graphQuad
    rw [hC']
    ring
  rcases hB.lt_or_eq with hB' | hB'
  · have hq := (graphQuad_pos_iff hb).2 hδ B w (by
      intro h; exact absurd (congrArg Prod.fst h) (by simpa using hB'.ne'))
    have : 0 < 2 * B * ((A - (B * θ ^ 2 + b * (2 * θ * w)) + B) / 2 - (B * gr + w * gθ)) := by
      rw [hkey]; nlinarith
    exact pos_of_mul_pos_right this (by positivity)
  · have hC0 : C = 0 := by
      rw [← hB', mul_zero] at hC
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hC (sq_nonneg _))
    have hA0 : 0 < A := by
      rcases hA.lt_or_eq with h | h
      · exact h
      · exact absurd ⟨h.symm, hB'.symm, hC0⟩ hV
    have hw0 : w = 0 := by rw [hwdef, hC0, ← hB']; simp
    rw [hw0, ← hB']
    simp only [zero_mul, mul_zero, add_zero, sub_zero]
    linarith

/-- A continuous function on `[0, 1]` that increases on the right of each point has
`φ 0 < φ 1`. -/
theorem lt_of_eventually_lt_right {φ : ℝ → ℝ} (hc : ContinuousOn φ (Icc 0 1))
    (h : ∀ s ∈ Ico (0 : ℝ) 1, ∀ᶠ t in 𝓝[>] s, φ s < φ t) : φ 0 < φ 1 := by
  have key : ∀ a ∈ Icc (0 : ℝ) 1, φ a ≤ φ 1 := by
    intro a ha
    have hcl : IsClosed ({t | φ a ≤ φ t} ∩ Icc a 1) := by
      have := (hc.mono (Icc_subset_Icc_left ha.1)).preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_Ici (a := φ a))
      rwa [inter_comm] at this
    exact hcl.Icc_subset_of_forall_mem_nhdsWithin (le_refl (φ a))
      (fun x hx => by
        filter_upwards [h x ⟨ha.1.trans hx.2.1, hx.2.2⟩] with t ht
        exact (show φ a ≤ φ x from hx.1).trans ht.le) ⟨ha.2, le_rfl⟩
  obtain ⟨t, ht, ht1⟩ := ((h 0 ⟨le_rfl, one_pos⟩).and (Ioo_mem_nhdsGT one_pos)).exists
  exact ht.trans_le (key t ⟨ht1.1.le, ht1.2.le⟩)

/-- The height above a piecewise spacelike graph increases strictly along `≼` in the region
`0 < r ≤ R`: along the straight segment of the development, near each time the height is one of
finitely many functions of positive derivative that agree at that time. -/
theorem height_lt_of_le_piecewise (hg : IsPiecewiseSpacelikeGraph g (stripSet R)) {x y : E0}
    (hxy : Le x y) (hx : 0 < rad x) (hy : rad y ≤ R) (hne : x ≠ y) : height g x < height g y := by
  have hrxy : rad x ≤ rad y := hxy.closed.2.1
  have hry : 0 < rad y := hx.trans_le hrxy
  obtain ⟨θ₁, θ₂, h₁, h₂, hV⟩ := hxy
  set P := lift x θ₁ with hP
  set Q := lift y θ₂ with hQ
  have hP1 : P.2.1 = rad x := rfl
  have hQ1 : Q.2.1 = rad y := rfl
  have hP2 : P.2.2 = -(rad x * θ₁) := rfl
  have hQ2 : Q.2.2 = -(rad y * θ₂) := rfl
  have hP0 : P.1 = 2 * x.1 + rad x * θ₁ ^ 2 - rad x := rfl
  have hQ0 : Q.1 = 2 * y.1 + rad y * θ₂ ^ 2 - rad y := rfl
  obtain ⟨hA, hB, hC⟩ := hV
  have hB1 : (Q - P).2.1 = rad y - rad x := by simp [hP1, hQ1]
  have hne' : ¬((Q - P).1 = 0 ∧ (Q - P).2.1 = 0 ∧ (Q - P).2.2 = 0) := by
    rintro ⟨e1, e2, e3⟩
    have hQP : Q = P := sub_eq_zero.1 (Prod.ext e1 (Prod.ext e2 e3))
    apply hne
    rw [← unlift_lift h₁, ← unlift_lift h₂]
    exact congrArg unlift hQP.symm
  set γ : ℝ → ℝ × ℝ := fun s => (P.2.1 + s * (Q - P).2.1,
    -(P.2.2 + s * (Q - P).2.2) / (P.2.1 + s * (Q - P).2.1)) with hγ
  have hγpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < P.2.1 + s * (Q - P).2.1 := fun s hs => by
    rw [hP1, hB1]; nlinarith [hs.1]
  have hγD : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ stripSet R := fun s hs =>
    ⟨hγpos s hs, by
      show P.2.1 + s * (Q - P).2.1 ≤ R
      rw [hP1, hB1]; nlinarith [hs.2]⟩
  have hγc : ∀ s ∈ Icc (0 : ℝ) 1, ContinuousAt γ s := fun s hs => by
    refine ContinuousAt.prodMk (by fun_prop) (ContinuousAt.div (by fun_prop) (by fun_prop)
      (hγpos s hs).ne')
  set φ := segHeight g P.1 P.2.1 P.2.2 (Q - P).1 (Q - P).2.1 (Q - P).2.2 with hφ
  -- the comparison with the pieces near a time
  have hcomp : ∀ s ∈ Icc (0 : ℝ) 1, ∃ F : Set (ℝ → ℝ), F.Finite ∧
      (∀ ψ ∈ F, ψ s = φ s ∧ ∃ e, HasDerivAt ψ e s ∧ 0 < e) ∧
      ∀ᶠ t in 𝓝 s, t ∈ Icc (0 : ℝ) 1 → ∃ ψ ∈ F, φ t = ψ t := by
    intro s hs
    obtain ⟨F, hF, h1, h2⟩ := hg.local (hγD s hs)
    refine ⟨(fun f => segHeight f P.1 P.2.1 P.2.2 (Q - P).1 (Q - P).2.1 (Q - P).2.2) '' F,
      hF.image _, ?_, ?_⟩
    · rintro _ ⟨f, hf, rfl⟩
      obtain ⟨e, L, hL, hδ⟩ := h1 f hf
      refine ⟨?_, hasDerivAt_segHeight_pos_at hL hδ (hγpos s hs) hB hA hC hne'⟩
      simp only [hφ, segHeight]
      exact congrArg _ e
    · filter_upwards [(hγc s hs).eventually h2] with t ht htI
      obtain ⟨f, hf, e⟩ := ht (hγD t htI)
      refine ⟨_, ⟨f, hf, rfl⟩, ?_⟩
      simp only [hφ, segHeight]
      exact congrArg _ e
  have hlt : φ 0 < φ 1 := by
    refine lt_of_eventually_lt_right (fun s hs N hN => ?_) fun s hs => ?_
    · obtain ⟨F, hF, h1, h2⟩ := hcomp s hs
      have h3 : ∀ᶠ t in 𝓝 s, ∀ ψ ∈ F, ψ t ∈ N := by
        refine (hF.eventually_all).2 fun ψ hψ => ?_
        obtain ⟨e, d, hd, -⟩ := h1 ψ hψ
        exact hd.continuousAt (by rw [e]; exact hN)
      rw [mem_map, mem_nhdsWithin_iff_eventually]
      filter_upwards [h2, h3] with t ht ht' htI
      obtain ⟨ψ, hψ, e⟩ := ht htI
      show φ t ∈ N
      rw [e]; exact ht' ψ hψ
    · obtain ⟨F, hF, h1, h2⟩ := hcomp s ⟨hs.1, hs.2.le⟩
      have h3 : ∀ᶠ t in 𝓝[>] s, ∀ ψ ∈ F, φ s < ψ t := by
        refine (hF.eventually_all).2 fun ψ hψ => ?_
        obtain ⟨e, d, hd, hd0⟩ := h1 ψ hψ
        have hs' := (hasDerivAt_iff_tendsto_slope.1 hd).eventually (lt_mem_nhds hd0)
        have hle : 𝓝[>] s ≤ 𝓝[≠] s := nhdsWithin_mono s fun t ht => ne_of_gt ht
        filter_upwards [hle hs', self_mem_nhdsWithin] with t ht hts
        have hts' : 0 < t - s := sub_pos.2 hts
        rw [slope_def_field, lt_div_iff₀ hts', zero_mul, e] at ht
        linarith
      filter_upwards [h3, nhdsWithin_le_nhds h2, Ioo_mem_nhdsGT hs.2] with t ht ht' htI
      obtain ⟨ψ, hψ, e⟩ := ht' ⟨hs.1.trans htI.1.le, htI.2.le⟩
      rw [e]; exact ht ψ hψ
  have e0 : φ 0 = heightAt g x θ₁ := by
    simp only [hφ, segHeight, zero_mul, add_zero, heightAt, hP0, hP1, hP2]
    have hθ : -(-(rad x * θ₁)) / rad x = θ₁ := by field_simp
    rw [hθ]
    ring
  have e1 : φ 1 = heightAt g y θ₂ := by
    simp only [hφ, segHeight, one_mul, Prod.fst_sub, Prod.snd_sub, add_sub_cancel, heightAt,
      hQ0, hQ1, hQ2]
    have hθ : -(-(rad y * θ₂)) / rad y = θ₂ := by field_simp
    rw [hθ]
    ring
  rw [← heightAt_eq_height hg.periodic h₁ hx, ← heightAt_eq_height hg.periodic h₂ hry, ← e0, ← e1]
  exact hlt

/-- The height above a piecewise spacelike graph is continuous on `{0 < r ≤ R}`. -/
theorem continuousOn_height (hg : IsPiecewiseSpacelikeGraph g (stripSet R)) :
    ContinuousOn (height g) {x : E0 | 0 < rad x ∧ rad x ≤ R} := by
  intro x hx
  have hgc := hg.continuousOn
  by_cases hs : x.2 ∈ Complex.slitPlane
  · have hpair : ContinuousAt (fun y : E0 => (rad y, Complex.arg y.2)) x :=
      continuous_rad.continuousAt.prodMk ((Complex.continuousAt_arg hs).comp
        continuous_snd.continuousAt)
    exact continuous_fst.continuousWithinAt.sub
      (ContinuousWithinAt.comp (f := fun y : E0 => (rad y, Complex.arg y.2)) (x := x)
        (hgc (rad x, Complex.arg x.2) hx) hpair.continuousWithinAt fun y hy => hy)
  · have hx0 : x.2 ≠ 0 := fun h => rad_pos.1 hx.1 h
    have hs' : -x.2 ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff] at hs ⊢
      push Not at hs
      left
      have hre : x.2.re ≠ 0 := fun h => hx0 (Complex.ext h hs.2)
      simp only [Complex.neg_re]
      exact neg_pos.2 (lt_of_le_of_ne hs.1 hre)
    have hpair : ContinuousAt (fun y : E0 => (rad y, Complex.arg (-y.2) + π)) x :=
      continuous_rad.continuousAt.prodMk
        (((Complex.continuousAt_arg hs').comp_of_eq continuous_snd.continuousAt.neg rfl).add
          continuousAt_const)
    have hk : ContinuousWithinAt (fun y : E0 => heightAt g y (Complex.arg (-y.2) + π))
        {x : E0 | 0 < rad x ∧ rad x ≤ R} x :=
      continuous_fst.continuousWithinAt.sub
        (ContinuousWithinAt.comp (f := fun y : E0 => (rad y, Complex.arg (-y.2) + π)) (x := x)
          (hgc (rad x, Complex.arg (-x.2) + π) hx) hpair.continuousWithinAt fun y hy => hy)
    exact hk.congr (fun y hy => (heightAt_eq_height hg.periodic (polar_neg_arg y) hy.1).symm)
      (heightAt_eq_height hg.periodic (polar_neg_arg x) hx.1).symm

/-- A piecewise spacelike graph over the closed disc whose height is continuous on
`{r ≤ R}`, axis included, is a spacelike disc graph (`GX.E0Surgery.IsSpacelikeDiscGraph`). -/
theorem isSpacelikeDiscGraph_of_piecewise (hg : IsPiecewiseSpacelikeGraph g (stripSet R))
    (hcont : ContinuousOn (height g) {x : E0 | rad x ≤ R}) : IsSpacelikeDiscGraph g R := by
  refine ⟨hg.periodic, hcont, fun x y hxy hy hne => ?_⟩
  rcases (rad_nonneg x).lt_or_eq with hx | hx
  · exact height_lt_of_le_piecewise hg hxy hx hy hne
  have hrx : rad x = 0 := hx.symm
  rcases (rad_nonneg y).lt_or_eq with hy0 | hy0
  swap
  · have hz : ∀ z : E0, rad z = 0 → height g z = z.1 - g (0, 0) := by
      intro z hz
      have hz2 : z.2 = 0 := norm_eq_zero.1 hz
      unfold height heightAt
      rw [hz, hz2, Complex.arg_zero]
    rw [hz x hrx, hz y hy0.symm]; linarith [fst_lt_of_le_of_ne hxy hne]
  obtain ⟨θ₁, θ₂, h₁, h₂, hV⟩ := hxy
  set P := lift x θ₁ with hP
  set Q := lift y θ₂ with hQ
  have hadm : Adm P := adm_lift x θ₁
  have hP1 : P.2.1 = 0 := hrx
  have hQ1 : Q.2.1 = rad y := rfl
  set w : ℝ → E0 := fun s => unlift (seg P Q s) with hw
  have hwr : ∀ s, 0 ≤ s → rad (w s) = s * rad y := by
    intro s hs
    rw [hw]; simp only
    rw [rad_unlift (adm_seg hadm hV hs).nonneg, seg_snd_fst, hP1, hQ1]; ring
  have hwD : ∀ s ∈ Icc (0 : ℝ) 1, rad (w s) ≤ R := fun s hs => by
    rw [hwr s hs.1]; nlinarith [hs.2]
  have hw0 : w 0 = x := by simp only [hw, seg_zero]; exact unlift_lift h₁
  have hw1 : w 1 = y := by simp only [hw, seg_one]; exact unlift_lift h₂
  have hmono : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, s < t →
      height g (w s) < height g (w t) := by
    intro s hs t ht hst
    refine height_lt_of_le_piecewise hg (le_unlift_seg hadm hV hs.1.le hst.le)
      (by rw [hwr s hs.1.le]; exact mul_pos hs.1 hy0)
      (hwD t ⟨ht.1.le, ht.2⟩) fun h => ?_
    have := congrArg rad h
    rw [hwr s hs.1.le, hwr t ht.1.le] at this
    nlinarith
  have hc : ContinuousOn (fun s => height g (w s)) (Icc 0 1) :=
    hcont.comp (continuousOn_unlift_seg hadm hV) hwD
  have hlim : Tendsto (fun s => height g (w s)) (𝓝[>] 0) (𝓝 (height g (w 0))) :=
    (hc 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left
      (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsGT one_pos) Ioo_subset_Icc_self))
  have h12 : height g (w 0) ≤ height g (w (1 / 2)) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with s hs
    exact (hmono s ⟨hs.1, by linarith [hs.2]⟩ (1 / 2) (by norm_num) hs.2).le
  have h3 := hmono (1 / 2) (by norm_num) 1 (by norm_num) (by norm_num)
  rw [hw0] at h12
  rw [hw1] at h3
  exact h12.trans_lt h3

end Pieces

/-! ### §2 Ends of a curve, and « inextendible » -/

section Ends

variable {X : Type} [TopologicalSpace X] {C : Causal.Causality X} {W : Opens X}
  {J : Set ℝ} {c : ℝ → X} {q : X}

/-- `q` is a past end point of `c` over `J`: `c` tends to `q` at the lower end of `J` (the
first point, if there is one). -/
def HasPastEnd (c : ℝ → X) (J : Set ℝ) (q : X) : Prop :=
  ∀ N ∈ 𝓝 q, ∃ t₀ ∈ J, ∀ t ∈ J, t ≤ t₀ → c t ∈ N

/-- `q` is a future end point of `c` over `J`. -/
def HasFutureEnd (c : ℝ → X) (J : Set ℝ) (q : X) : Prop :=
  ∀ N ∈ 𝓝 q, ∃ t₀ ∈ J, ∀ t ∈ J, t₀ ≤ t → c t ∈ N

theorem hasPastEnd_neg_iff : HasPastEnd (fun t => c (-t)) (-J) q ↔ HasFutureEnd c J q := by
  constructor
  · intro h N hN
    obtain ⟨t₀, ht₀, h'⟩ := h N hN
    exact ⟨-t₀, ht₀, fun t ht htt => by
      simpa using h' (-t) (by simpa using ht) (by linarith)⟩
  · intro h N hN
    obtain ⟨t₀, ht₀, h'⟩ := h N hN
    exact ⟨-t₀, by simpa using ht₀, fun t ht htt => h' (-t) ht (by linarith)⟩

/-- A past end point lies in every closed set that contains the beginning of the curve. -/
theorem HasPastEnd.mem_of_isClosed (h : HasPastEnd c J q) {Z : Set X} (hZ : IsClosed Z) {t₀ : ℝ}
    (ht₀ : t₀ ∈ J) (hc : ∀ t ∈ J, t ≤ t₀ → c t ∈ Z) : q ∈ Z := by
  by_contra hq
  obtain ⟨t₁, ht₁, h'⟩ := h _ (hZ.isOpen_compl.mem_nhds hq)
  rcases le_total t₀ t₁ with h01 | h01
  · exact h' t₀ ht₀ h01 (hc t₀ ht₀ le_rfl)
  · exact h' t₁ ht₁ le_rfl (hc t₁ ht₁ h01)

theorem HasFutureEnd.mem_of_isClosed (h : HasFutureEnd c J q) {Z : Set X} (hZ : IsClosed Z)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (hc : ∀ t ∈ J, t₀ ≤ t → c t ∈ Z) : q ∈ Z := by
  by_contra hq
  obtain ⟨t₁, ht₁, h'⟩ := h _ (hZ.isOpen_compl.mem_nhds hq)
  rcases le_total t₀ t₁ with h01 | h01
  · exact h' t₁ ht₁ le_rfl (hc t₁ ht₁ h01)
  · exact h' t₀ ht₀ h01 (hc t₀ ht₀ le_rfl)

/-- A curve that extends at its past end inside `W` has a past end point in `W`. -/
theorem exists_hasPastEnd_of_pastExtensible (hJ : J.Nonempty) (h : C.PastExtensible W J c) :
    ∃ q ∈ W, HasPastEnd c J q := by
  obtain ⟨I', c', hcurve, ⟨φ, hφ, hmaps, -, heq, hend⟩, ⟨t', ht', hgrow⟩⟩ := h
  have hbelow : ∀ s ∈ J, t' < φ s := by
    intro s hs
    by_contra hle
    obtain ⟨s₀, hs₀, e⟩ := hend s hs t' ht' (not_lt.1 hle)
    exact hgrow s₀ hs₀ (by rw [← e]; exact heq s₀ hs₀)
  have hbdd : BddBelow (φ '' J) := ⟨t', by rintro _ ⟨s, hs, rfl⟩; exact (hbelow s hs).le⟩
  obtain ⟨j, hj⟩ := hJ
  set β := sInf (φ '' J) with hβ
  have hβle : ∀ s ∈ J, β ≤ φ s := fun s hs => csInf_le hbdd ⟨s, hs, rfl⟩
  have hβt : t' ≤ β := le_csInf ⟨_, j, hj, rfl⟩ (by rintro _ ⟨s, hs, rfl⟩; exact (hbelow s hs).le)
  have hβI : β ∈ I' := hcurve.ordConnected.out ht' (hmaps hj) ⟨hβt, hβle j hj⟩
  refine ⟨c' β, hcurve.mem hβI, fun N hN => ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    (continuousOn_of_causalCurveIn hcurve β hβI hN)
  obtain ⟨_, ⟨s₀, hs₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (⟨_, j, hj, rfl⟩ : (φ '' J).Nonempty)
    (show sInf (φ '' J) < β + δ by linarith)
  refine ⟨s₀, hs₀, fun t ht hts => ?_⟩
  rw [← heq t ht]
  refine hball ⟨?_, hmaps ht⟩
  have h1 := hβle t ht
  have h2 := hφ.monotoneOn ht hs₀ hts
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- A causal curve of `W` with a past end point in `W` extends there, in a strongly causal,
causally arc-connected, causal space with closed causal pasts where no point of `W` is alone in its
past. -/
theorem pastExtensible_of_hasPastEnd (hJm : ∀ x, IsClosed (C.Jminus ⊤ {x}))
    (hSC : C.StronglyCausal) (hC : C.CausallyArcConnected) (hcaus : C.IsCausal)
    (hc : C.CausalCurveIn W J c) (hq : q ∈ W) (hne : ∀ p ∈ W, C.Jminus W {p} ≠ {p})
    (h : HasPastEnd c J q) : C.PastExtensible W J c := by
  by_cases hmin : ∃ a, IsLeast J a
  · obtain ⟨a, ha⟩ := hmin
    exact Causal.Causality.pastExtensible_of_isLeast hC hcaus hc ha (hne _ (hc.mem ha.1))
  have htan : ∀ t, Real.tan (Real.arctan t) = t := Real.tan_arctan
  set J₁ := Real.arctan '' J with hJ₁
  have hsub : J₁ ⊆ Ioo (-(π / 2)) (π / 2) := by
    rintro _ ⟨t, -, rfl⟩
    exact ⟨Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t⟩
  have hmaps : MapsTo Real.tan J₁ J := by
    rintro _ ⟨t, ht, rfl⟩; rw [htan]; exact ht
  have hoc : J₁.OrdConnected := isPreconnected_iff_ordConnected.1
    (hc.ordConnected.isPreconnected.image _ Real.continuous_arctan.continuousOn)
  have hdc : C.CausalCurveIn W J₁ (c ∘ Real.tan) :=
    hc.comp (hc.nonempty.image _) hoc (Real.strictMonoOn_tan.mono hsub)
      (Real.continuousOn_tan_Ioo.mono hsub) hmaps
  have hglb : IsGLB J₁ (sInf J₁) :=
    isGLB_csInf hdc.nonempty ⟨-(π / 2), fun x hx => (hsub hx).1.le⟩
  have hnot : sInf J₁ ∉ J₁ := by
    rintro ⟨a, ha, e⟩
    refine hmin ⟨a, ha, fun t ht => ?_⟩
    have := hglb.1 ⟨t, ht, rfl⟩
    rw [← e] at this
    exact Real.arctan_strictMono.le_iff_le.1 this
  have hgt : ∀ t ∈ J₁, sInf J₁ < t := fun t ht =>
    lt_of_le_of_ne (hglb.1 ht) fun e => hnot (e ▸ ht)
  have hlim : Tendsto (c ∘ Real.tan) (𝓝[>] sInf J₁) (𝓝 q) := by
    intro N hN
    obtain ⟨t₀, ht₀, h'⟩ := h N hN
    have ht₁ : Real.arctan t₀ ∈ J₁ := ⟨t₀, ht₀, rfl⟩
    rw [mem_map]
    filter_upwards [Ioo_mem_nhdsGT (hgt _ ht₁)] with s hs
    obtain ⟨u, hu, rfl⟩ := Causal.Flat.Ioo_subset_of_isGLB hoc hglb ht₁ hs
    show c (Real.tan (Real.arctan u)) ∈ N
    rw [htan]
    exact h' u hu (Real.arctan_strictMono.lt_iff_lt.1 hs.2).le
  have hext := Causal.Causality.pastExtensible_of_tendsto_opens hJm hSC hC hcaus hdc hq hgt
    (Causal.Flat.ordConnected_insert_of_isGLB hoc hglb) hlim (hne q hq)
  exact hext.of_comp (ψ := Real.arctan) (Real.arctan_strictMono.strictMonoOn _)
    (mapsTo_image _ _) (surjOn_image _ _) fun t _ => by simp only [Function.comp, htan]

/-- « Inextendible » in an open set `W` of `𝔼₀`: the library's notion (no causal curve of `W`
strictly extends `c`) says exactly that `c` is a causal curve of `W` without an end point in `W`. -/
theorem inextensible_iff_no_end {W : Opens E0} {c : ℝ → E0} :
    causality.Inextensible W J c ↔ causality.CausalCurveIn W J c ∧
      ∀ q ∈ W, ¬ HasPastEnd c J q ∧ ¬ HasFutureEnd c J q := by
  rw [Causal.Causality.inextensible_iff]
  constructor
  · rintro ⟨⟨hc, h1⟩, -, h2⟩
    refine ⟨hc, fun q hq => ⟨fun h => h1 ?_, fun h => h2 ?_⟩⟩
    · exact pastExtensible_of_hasPastEnd isClosed_Jminus stronglyCausal causallyArcConnected
        isCausal hc hq (fun p hp => Jminus_ne_singleton hp) h
    · apply Causal.Causality.FutureExtensible.of_dual_reverse
      exact pastExtensible_of_hasPastEnd (C := causality.dual) isClosed_Jplus
        (Causal.Causality.dual_stronglyCausal.2 stronglyCausal)
        (Causal.Causality.dual_causallyArcConnectedOn.2 causallyArcConnected)
        (Causal.Causality.dual_isCausal.2 isCausal) hc.reverse hq
        (fun p hp => Jplus_ne_singleton hp) (hasPastEnd_neg_iff.2 h)
  · rintro ⟨hc, h⟩
    refine ⟨⟨hc, fun he => ?_⟩, hc, fun he => ?_⟩
    · obtain ⟨q, hq, hq'⟩ := exists_hasPastEnd_of_pastExtensible hc.nonempty he
      exact (h q hq).1 hq'
    · have he' : causality.dual.PastExtensible W (-J) (fun t => c (-t)) :=
        Causal.Causality.PastExtensible.of_dual_reverse (C := causality.dual) (I := -J)
          (c := fun t => c (-t)) (by simpa using he)
      obtain ⟨q, hq, hq'⟩ := exists_hasPastEnd_of_pastExtensible hc.reverse.nonempty he'
      exact (h q hq).2 (hasPastEnd_neg_iff.1 hq')

/-- A `≼`-increasing curve of `𝔼₀` along which `τ` is bounded below has a past end point. -/
theorem exists_hasPastEnd {c : ℝ → E0} (hJ : J.Nonempty)
    (hmono : ∀ s ∈ J, ∀ t ∈ J, s ≤ t → Le (c s) (c t))
    (hbdd : ∃ m : ℝ, ∀ t ∈ J, m ≤ (c t).1) : ∃ q, HasPastEnd c J q := by
  haveI : Nonempty J := hJ.to_subtype
  obtain ⟨m, hm⟩ := hbdd
  set T : Set ℝ := (fun t => (c t).1) '' J
  have hTb : BddBelow T := ⟨m, by rintro _ ⟨t, ht, rfl⟩; exact hm t ht⟩
  have hcau : Cauchy (map (fun t : J => c t) atBot) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hJ.image _ : T.Nonempty)
      (lt_add_of_pos_right (sInf T) (by positivity : 0 < ε / 3))
    refine ⟨(fun t : J => c t) '' Iic ⟨u, hu⟩, image_mem_map (Iic_mem_atBot _), ?_⟩
    have key : ∀ s ∈ J, ∀ t ∈ J, s ≤ t → t ≤ u → dist (c s) (c t) < ε := by
      intro s hs t ht hst htu
      have h1 := (hmono s hs t ht hst).dist_le
      have h2 := fst_le_of_le (hmono t ht u hu htu)
      have h3 : sInf T ≤ (c s).1 := csInf_le hTb ⟨s, hs, rfl⟩
      simp only at hlt
      linarith
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rcases le_total (s : ℝ) t with h | h
    · exact key s s.2 t t.2 h ht
    · rw [dist_comm]; exact key t t.2 s s.2 h hs
  obtain ⟨q, hq⟩ := CompleteSpace.complete hcau
  refine ⟨q, fun N hN => ?_⟩
  obtain ⟨t₀, ht₀⟩ := eventually_atBot.1 (show ∀ᶠ t : J in atBot, c t ∈ N from hq hN)
  exact ⟨t₀, t₀.2, fun t ht htt => ht₀ ⟨t, ht⟩ htt⟩

/-- A `≼`-increasing curve of `𝔼₀` along which `τ` is bounded above has a future end point. -/
theorem exists_hasFutureEnd {c : ℝ → E0} (hJ : J.Nonempty)
    (hmono : ∀ s ∈ J, ∀ t ∈ J, s ≤ t → Le (c s) (c t))
    (hbdd : ∃ m : ℝ, ∀ t ∈ J, (c t).1 ≤ m) : ∃ q, HasFutureEnd c J q := by
  haveI : Nonempty J := hJ.to_subtype
  obtain ⟨m, hm⟩ := hbdd
  set T : Set ℝ := (fun t => (c t).1) '' J
  have hTb : BddAbove T := ⟨m, by rintro _ ⟨t, ht, rfl⟩; exact hm t ht⟩
  have hcau : Cauchy (map (fun t : J => c t) atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hJ.image _ : T.Nonempty)
      (sub_lt_self (sSup T) (by positivity : 0 < ε / 3))
    refine ⟨(fun t : J => c t) '' Ici ⟨u, hu⟩, image_mem_map (Ici_mem_atTop _), ?_⟩
    have key : ∀ s ∈ J, ∀ t ∈ J, s ≤ t → u ≤ s → dist (c s) (c t) < ε := by
      intro s hs t ht hst hus
      have h1 := (hmono s hs t ht hst).dist_le
      have h2 := fst_le_of_le (hmono u hu s hs hus)
      have h3 : (c t).1 ≤ sSup T := le_csSup hTb ⟨t, ht, rfl⟩
      simp only at hlt
      linarith
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rcases le_total (s : ℝ) t with h | h
    · exact key s s.2 t t.2 h hs
    · rw [dist_comm]; exact key t t.2 s s.2 h ht
  obtain ⟨q, hq⟩ := CompleteSpace.complete hcau
  refine ⟨q, fun N hN => ?_⟩
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (show ∀ᶠ t : J in atTop, c t ∈ N from hq hN)
  exact ⟨t₀, t₀.2, fun t ht htt => ht₀ ⟨t, ht⟩ htt⟩

end Ends

/-! ### §3 Curves of a (blunt) spear, and their supremum -/

section Curves

/-- A curve as in Lemmas 2.9 and 2.10 (l.886, l.898), for `S` a spear or a blunt spear: a
future causal curve of `𝔼₀` in `S`, which is a closed subset of `S`, and whose restriction to
`Int(S)` is not empty and inextendible (a causal curve of the open set `Int(S)`, over a non-empty
interval, that no causal curve of `Int(S)` strictly extends). -/
structure IsSpearCurve (S : Set E0) (c : ℝ → E0) (I : Set ℝ) : Prop where
  curve : causality.CausalCurveIn ⊤ I c
  mapsTo : MapsTo c I S
  closed : IsClosed ((↑) ⁻¹' (c '' I) : Set S)
  inextendible : causality.Inextensible ⟨interior S, isOpen_interior⟩ (I ∩ c ⁻¹' interior S) c

/-- `sup(c) = s`, `s ∈ S ∪ {+∞}` (l.889, l.916): `s = +∞` and `lim τ∘c = +∞`, or `s` is the
least upper bound of `c` in `S` for `≤`. -/
def IsSup (S : Set E0) (c : ℝ → E0) (I : Set ℝ) (s : WithTop E0) : Prop :=
  (s = ⊤ ∧ ∀ M : ℝ, ∃ t₀ ∈ I, ∀ t ∈ I, t₀ ≤ t → M ≤ (c t).1) ∨
    ∃ q : E0, s = q ∧ q ∈ S ∧ (∀ t ∈ I, causality.le ⊤ (c t) q) ∧
      ∀ q' ∈ S, (∀ t ∈ I, causality.le ⊤ (c t) q') → causality.le ⊤ q q'

variable {S : Set E0} {c : ℝ → E0} {I : Set ℝ} {v R : ℝ}

theorem IsSpearCurve.le (hc : IsSpearCurve S c I) :
    ∀ s ∈ I, ∀ t ∈ I, s ≤ t → Le (c s) (c t) :=
  fun _ hs _ ht h => E0.le_of_le (hc.curve.le_of_le hs ht h)

theorem IsSpearCurve.mem_of_closure (hc : IsSpearCurve S c I) {q : E0} (hq : q ∈ S)
    (hcl : q ∈ closure (c '' I)) : q ∈ c '' I := by
  obtain ⟨K, hK, e⟩ := isClosed_induced_iff.1 hc.closed
  have hsub : c '' I ⊆ K := by
    rintro _ ⟨t, ht, rfl⟩
    have : (⟨c t, hc.mapsTo ht⟩ : S) ∈ ((↑) ⁻¹' K : Set S) := by rw [e]; exact ⟨t, ht, rfl⟩
    exact this
  have : (⟨q, hq⟩ : S) ∈ ((↑) ⁻¹' K : Set S) := closure_minimal hsub hK hcl
  rw [e] at this
  exact this

theorem IsSup.top_iff_unbounded (hmono : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → Le (c s) (c t)) :
    IsSup S c I ⊤ ↔ ∀ M : ℝ, ∃ t ∈ I, M ≤ (c t).1 := by
  constructor
  · rintro (⟨-, h⟩ | ⟨q, hq, -⟩) M
    · obtain ⟨t, ht, h'⟩ := h M; exact ⟨t, ht, h' t ht le_rfl⟩
    · exact absurd hq.symm (WithTop.coe_ne_top)
  · intro h
    refine Or.inl ⟨rfl, fun M => ?_⟩
    obtain ⟨t, ht, h'⟩ := h M
    exact ⟨t, ht, fun u hu htu => h'.trans (fst_le_of_le (hmono t ht u hu htu))⟩

/-- `sup(c)` is unique. -/
theorem IsSup.unique {s s' : WithTop E0} (h : IsSup S c I s)
    (h' : IsSup S c I s') : s = s' := by
  have key : ∀ q : E0, (∀ t ∈ I, causality.le ⊤ (c t) q) →
      ¬ ∀ M : ℝ, ∃ t₀ ∈ I, ∀ t ∈ I, t₀ ≤ t → M ≤ (c t).1 := by
    intro q hq hM
    obtain ⟨t, ht, h1⟩ := hM (q.1 + 1)
    have := fst_le_of_le (E0.le_of_le (hq t ht))
    linarith [h1 t ht le_rfl]
  rcases h with ⟨rfl, h⟩ | ⟨q, rfl, hqS, hq, hl⟩ <;>
    rcases h' with ⟨rfl, h'⟩ | ⟨q', rfl, hqS', hq', hl'⟩
  · rfl
  · exact absurd h (key q' hq')
  · exact absurd h' (key q hq)
  · exact congrArg _ (isCausal (hl q' hqS' hq') (hl' q hqS hq))

/-- A greatest point of the curve is its supremum. -/
theorem isSup_of_greatest {q : E0} (hq : q ∈ c '' I) (hS : MapsTo c I S)
    (hmax : ∀ t ∈ I, Le (c t) q) : IsSup S c I q := by
  obtain ⟨t, ht, rfl⟩ := hq
  exact Or.inr ⟨c t, rfl, hS ht, fun u hu => le_top_iff.2 (hmax u hu), fun q' _ h => h t ht⟩

/-- What the proofs use of `S`: it is the part `{f ≥ v}` of a region `D ⊆ {r ≤ R}` (`{r ≤ R}` for a
spear, `{0 < r ≤ R}` for a blunt spear) and its interior is `{f > v, r < R} ∩ D`. -/
structure IsSpearRegion (S D : Set E0) (v R : ℝ) : Prop where
  rad_le : ∀ x ∈ D, rad x ≤ R
  up : ∀ x ∈ D, ∀ y : E0, rad x ≤ rad y → rad y ≤ R → y ∈ D
  mem_iff : ∀ x, x ∈ S ↔ v ≤ fcoord x ∧ x ∈ D
  mem_interior : ∀ x, x ∈ interior S ↔ v < fcoord x ∧ rad x < R ∧ x ∈ D

theorem isSpearRegion_spear (hR : 0 < R) :
    IsSpearRegion (spear v R) {x | rad x ≤ R} v R where
  rad_le _ hx := hx
  up _ _ _ _ h := h
  mem_iff _ := Iff.rfl
  mem_interior x := by
    rw [interior_spear hR]
    exact ⟨fun h => ⟨h.1, h.2, h.2.le⟩, fun h => ⟨h.1, h.2.1⟩⟩

theorem interior_bspear (hR : 0 < R) :
    interior (bspear v R) = {x | v < fcoord x ∧ 0 < rad x ∧ rad x < R} := by
  rw [bspear_eq_spear_diff_axis, sdiff_eq, interior_inter, interior_spear hR,
    isClosed_axis.isOpen_compl.interior_eq]
  ext x
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, rad_pos.2 h3, h2⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3⟩, rad_pos.1 h2⟩

theorem isSpearRegion_bspear (hR : 0 < R) :
    IsSpearRegion (bspear v R) {x | 0 < rad x ∧ rad x ≤ R} v R where
  rad_le _ hx := hx.2
  up _ hx _ h h' := ⟨hx.1.trans_le h, h'⟩
  mem_iff _ := Iff.rfl
  mem_interior x := by
    rw [interior_bspear hR]
    exact ⟨fun h => ⟨h.1, h.2.2, h.2.1, h.2.2.le⟩, fun h => ⟨h.1, h.2.2.1, h.2.1⟩⟩

theorem fcoord_le_of_le {x y : E0} (h : Le x y) : fcoord x ≤ fcoord y :=
  (calculus_le (le_top_iff.2 h)).2.2.2.2.1

theorem fst_ge_of_fcoord {x : E0} (h : v ≤ fcoord x) : v ≤ x.1 := by
  have := rad_nonneg x
  simp only [fcoord] at h
  linarith

/-- The past end (l.924 « `inf(c)` is in the head », l.929 « could be on the singular line »): the
curve has a point on the head with `r < R`, or it has a past end point outside `D` (on the
axis, for a blunt spear). -/
theorem IsSpearCurve.past {D : Set E0} (hS : IsSpearRegion S D v R) (hc : IsSpearCurve S c I) :
    (∃ t ∈ I, fcoord (c t) = v ∧ rad (c t) < R) ∨
      ∃ q, q ∉ D ∧ rad q ≤ R ∧ HasPastEnd c I q := by
  obtain ⟨hin, hno⟩ := inextensible_iff_no_end.1 hc.inextendible
  obtain ⟨t₀, ht₀, h₀⟩ := hin.nonempty
  have h₀' := (hS.mem_interior _).1 h₀
  by_cases hhead : ∃ t ∈ I, fcoord (c t) = v ∧ rad (c t) < R
  · exact Or.inl hhead
  right
  have hint : ∀ t ∈ I, t ≤ t₀ → c t ∈ interior S := by
    intro t ht htt
    have hr := (rad_le_of_le (hc.le t ht t₀ ht₀ htt)).trans_lt h₀'.2.1
    have hSt := (hS.mem_iff _).1 (hc.mapsTo ht)
    exact (hS.mem_interior _).2 ⟨lt_of_le_of_ne hSt.1 fun e => hhead ⟨t, ht, e.symm, hr⟩, hr, hSt.2⟩
  obtain ⟨q, hq⟩ := exists_hasPastEnd ⟨t₀, ht₀⟩ hc.le
    ⟨v, fun t ht => fst_ge_of_fcoord ((hS.mem_iff _).1 (hc.mapsTo ht)).1⟩
  have hqr : rad q ≤ rad (c t₀) :=
    hq.mem_of_isClosed (isClosed_le continuous_rad continuous_const) ht₀
      fun t ht htt => rad_le_of_le (hc.le t ht t₀ ht₀ htt)
  have hqf : v ≤ fcoord q := hq.mem_of_isClosed (isClosed_le continuous_const continuous_fcoord) ht₀
      fun t ht _ => ((hS.mem_iff _).1 (hc.mapsTo ht)).1
  have hqR := hqr.trans_lt h₀'.2.1
  refine ⟨q, fun hqD => ?_, hqR.le, hq⟩
  have hqc : q ∈ c '' I := hc.mem_of_closure ((hS.mem_iff _).2 ⟨hqf, hqD⟩)
    (hq.mem_of_isClosed isClosed_closure ht₀ fun t ht _ => subset_closure ⟨t, ht, rfl⟩)
  have hqv : v < fcoord q := by
    obtain ⟨t, ht, e⟩ := hqc
    exact lt_of_le_of_ne hqf fun e' => hhead ⟨t, ht, by rw [e]; exact e'.symm, by rw [e]; exact hqR⟩
  refine (hno q ((hS.mem_interior _).2 ⟨hqv, hqR, hqD⟩)).1 fun N hN => ?_
  obtain ⟨t₁, ht₁, h₁⟩ := hq N hN
  rcases le_total t₀ t₁ with h | h
  · exact ⟨t₀, ⟨ht₀, h₀⟩, fun t ht htt => h₁ t ht.1 (htt.trans h)⟩
  · exact ⟨t₁, ⟨ht₁, hint t₁ ht₁ h⟩, fun t ht htt => h₁ t ht.1 htt⟩

/-- The future end (l.924 « `sup(c)` is in the boundary of the shaft of `S` or `+∞` »): `τ` is
unbounded along the curve, or the curve has a greatest point, and it is on `r = R`. -/
theorem IsSpearCurve.future {D : Set E0} (hS : IsSpearRegion S D v R) (hc : IsSpearCurve S c I) :
    (∀ M : ℝ, ∃ t ∈ I, M ≤ (c t).1) ∨
      ∃ q ∈ c '' I, rad q = R ∧ ∀ t ∈ I, Le (c t) q := by
  obtain ⟨hin, hno⟩ := inextensible_iff_no_end.1 hc.inextendible
  obtain ⟨t₀, ht₀, h₀⟩ := hin.nonempty
  have h₀' := (hS.mem_interior _).1 h₀
  by_cases hub : ∀ M : ℝ, ∃ t ∈ I, M ≤ (c t).1
  · exact Or.inl hub
  right
  push Not at hub
  obtain ⟨M, hM⟩ := hub
  obtain ⟨q, hq⟩ := exists_hasFutureEnd ⟨t₀, ht₀⟩ hc.le ⟨M, fun t ht => (hM t ht).le⟩
  have hqr : rad (c t₀) ≤ rad q :=
    hq.mem_of_isClosed (isClosed_le continuous_const continuous_rad) ht₀
      fun t ht htt => rad_le_of_le (hc.le t₀ ht₀ t ht htt)
  have hqf : fcoord (c t₀) ≤ fcoord q :=
    hq.mem_of_isClosed (isClosed_le continuous_const continuous_fcoord) ht₀
      fun t ht htt => fcoord_le_of_le (hc.le t₀ ht₀ t ht htt)
  have hqR : rad q ≤ R := hq.mem_of_isClosed (isClosed_le continuous_rad continuous_const) ht₀
      fun t ht _ => hS.rad_le _ ((hS.mem_iff _).1 (hc.mapsTo ht)).2
  have hqD : q ∈ D := hS.up _ h₀'.2.2 q hqr hqR
  have hqv : v < fcoord q := h₀'.1.trans_le hqf
  have hqc : q ∈ c '' I := hc.mem_of_closure ((hS.mem_iff _).2 ⟨hqv.le, hqD⟩)
    (hq.mem_of_isClosed isClosed_closure ht₀ fun t ht _ => subset_closure ⟨t, ht, rfl⟩)
  have hmax : ∀ t ∈ I, Le (c t) q := by
    obtain ⟨t₁, ht₁, e⟩ := hqc
    intro t ht
    rcases le_total t t₁ with h | h
    · rw [← e]; exact hc.le t ht t₁ ht₁ h
    · have h1 : (c t).1 ≤ q.1 :=
        hq.mem_of_isClosed (isClosed_le continuous_const continuous_fst) ht
          fun u hu huu => fst_le_of_le (hc.le t ht u hu huu)
      have h2 := hc.le t₁ ht₁ t ht h
      by_cases hne : c t₁ = c t
      · rw [← hne, e]; exact le_refl' q
      · have := fst_lt_of_le_of_ne h2 hne
        rw [e] at this
        linarith
  refine ⟨q, hqc, ?_, hmax⟩
  by_contra hne
  have hqR' : rad q < R := lt_of_le_of_ne hqR hne
  refine (hno q ((hS.mem_interior _).2 ⟨hqv, hqR', hqD⟩)).2 fun N hN => ?_
  obtain ⟨t₁, ht₁, h₁⟩ := hq N hN
  have hint : ∀ t ∈ I, t₀ ≤ t → c t ∈ interior S := fun t ht htt =>
    (hS.mem_interior _).2 ⟨h₀'.1.trans_le (fcoord_le_of_le (hc.le t₀ ht₀ t ht htt)),
      (rad_le_of_le (hmax t ht)).trans_lt hqR', ((hS.mem_iff _).1 (hc.mapsTo ht)).2⟩
  rcases le_total t₀ t₁ with h | h
  · exact ⟨t₁, ⟨ht₁, hint t₁ ht₁ h⟩, fun t ht htt => h₁ t ht.1 htt⟩
  · exact ⟨t₀, ⟨ht₀, h₀⟩, fun t ht htt => h₁ t ht.1 (h.trans htt)⟩

/-- `sup(c)` exists, for a curve of a (blunt) spear as in the lemmas. -/
theorem IsSpearCurve.existsUnique_sup {D : Set E0} (hS : IsSpearRegion S D v R)
    (hc : IsSpearCurve S c I) : ∃! s, IsSup S c I s := by
  rcases hc.future hS with h | ⟨q, hq, -, hmax⟩
  · exact ⟨⊤, (IsSup.top_iff_unbounded hc.le).2 h, fun s hs =>
      hs.unique ((IsSup.top_iff_unbounded hc.le).2 h)⟩
  · have h := isSup_of_greatest (S := S) hq hc.mapsTo hmax
    exact ⟨q, h, fun s hs => hs.unique h⟩

end Curves

/-! ### §4 The count -/

section Count

variable {S D G : Set E0} {g : ℝ × ℝ → ℝ} {c : ℝ → E0} {I : Set ℝ} {v R : ℝ}

/-- What the proofs use of the graph `G` of `g` over `D`, in the (blunt) spear `S`. -/
structure IsSpearGraph (S D G : Set E0) (g : ℝ × ℝ → ℝ) (v R : ℝ) : Prop where
  region : IsSpearRegion S D v R
  mem_iff : ∀ x, x ∈ G ↔ x ∈ D ∧ height g x = 0
  subset : G ⊆ S
  cont : ContinuousOn (height g) D
  lt : ∀ x ∈ D, ∀ y ∈ D, Le x y → x ≠ y → height g x < height g y
  bound : ∀ x ∈ D, ∃ B, ∀ y ∈ D, rad x ≤ rad y → y.1 - height g y ≤ B

theorem IsSpearGraph.le (hG : IsSpearGraph S D G g v R) {x y : E0} (hx : x ∈ D) (hy : y ∈ D)
    (h : Le x y) : height g x ≤ height g y := by
  by_cases hne : x = y
  · rw [hne]
  · exact (hG.lt x hx y hy h hne).le

/-- The point of the graph on the vertical line of `x`. -/
theorem IsSpearGraph.foot_mem (hG : IsSpearGraph S D G g v R) {x : E0} (hx : x ∈ D) :
    ((x.1 - height g x, x.2) : E0) ∈ G := by
  refine (hG.mem_iff _).2 ⟨hG.region.up x hx _ le_rfl (hG.region.rad_le x hx), ?_⟩
  simp only [height, heightAt, rad]
  ring

/-- The head of the spear, `r < R`, is strictly below the graph (l.924): the graph would leave the
spear on the rim of the head otherwise. -/
theorem IsSpearGraph.head_below (hG : IsSpearGraph S D G g v R) {x : E0} (hx : x ∈ D)
    (hv : fcoord x = v) (hr : rad x < R) : height g x < 0 := by
  by_contra hnot
  have h0 : 0 ≤ height g x := not_lt.1 hnot
  have hR : 0 < R := (rad_nonneg x).trans_lt hr
  have key : ∀ y ∈ D, fcoord y = v → height g y ≤ 0 := by
    intro y hy hyv
    have h1 := ((hG.region.mem_iff _).1 (hG.subset (hG.foot_mem hy))).1
    simp only [fcoord, rad] at h1 hyv
    linarith
  set w : E0 := (v + R / 2, (R : ℂ) * Complex.exp (Complex.arg x.2 * Complex.I)) with hw
  have hrw : rad w = R := by
    simp only [hw, rad, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, mul_one, abs_of_pos hR]
  have hwD : w ∈ D := hG.region.up x hx w (by rw [hrw]; exact hr.le) hrw.le
  have hwv : fcoord w = v := by simp only [fcoord, hrw]; simp only [hw]; ring
  have hx1 : x.1 = v + rad x / 2 := by rw [← hv]; simp only [fcoord]; ring
  have hle : Le x w := by
    refine le_iff_closed.2 ⟨Complex.arg x.2, Complex.arg x.2, polar_arg x, ?_, ?_, ?_, ?_⟩
    · unfold Polar; rw [hrw]
    · simp only [hw]; linarith
    · rw [hrw]; exact hr.le
    · rw [hrw, hx1]; simp only [hw]; apply le_of_eq; ring
  have hne : x ≠ w := fun h => by rw [h, hrw] at hr; exact lt_irrefl _ hr
  linarith [hG.lt x hx w hwD hle hne, key w hwD hwv]

/-- `C = G ∩ ∂S` is the circle `r = R` of the graph. -/
theorem IsSpearGraph.mem_frontier_iff (hG : IsSpearGraph S D G g v R) {x : E0} (hx : x ∈ G) :
    x ∈ frontier S ↔ rad x = R := by
  have hxS := hG.subset hx
  have hxD := ((hG.mem_iff x).1 hx).1
  have hxf := ((hG.region.mem_iff x).1 hxS).1
  constructor
  · intro h
    by_contra hne
    have hr : rad x < R := lt_of_le_of_ne (hG.region.rad_le x hxD) hne
    rcases hxf.lt_or_eq with h1 | h1
    · exact h.2 ((hG.region.mem_interior x).2 ⟨h1, hr, hxD⟩)
    · exact (hG.head_below hxD h1.symm hr).ne ((hG.mem_iff x).1 hx).2
  · intro h
    refine ⟨subset_closure hxS, fun h' => ?_⟩
    exact ((hG.region.mem_interior x).1 h').2.1.ne h

/-- On the rim `r = R`, `J⁺(C)` is « on or above the graph ». -/
theorem IsSpearGraph.mem_Jplus_iff (hG : IsSpearGraph S D G g v R) {x : E0} (hx : x ∈ D)
    (hxR : rad x = R) :
    x ∈ causality.Jplus ⊤ (G ∩ frontier S) ↔ 0 ≤ height g x := by
  constructor
  · rintro ⟨y, ⟨hy, -⟩, hyx⟩
    obtain ⟨hyD, hy0⟩ := (hG.mem_iff y).1 hy
    rw [← hy0]
    exact hG.le hyD hx (le_top_iff.1 hyx)
  · intro h
    have hm := hG.foot_mem hx
    exact ⟨_, ⟨hm, (hG.mem_frontier_iff hm).2 hxR⟩,
      le_vertical_top (τ := x.1 - height g x) (τ' := x.1) (z := x.2) (by linarith)⟩

/-- A causal curve of `D` meets the graph once if the height changes sign along it. -/
theorem IsSpearGraph.encard_eq (hG : IsSpearGraph S D G g v R) (hI : I.OrdConnected)
    (hc : ContinuousOn c I) (hmono : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → Le (c s) (c t))
    (hD : MapsTo c I D) (hpast : ∃ t ∈ I, height g (c t) < 0) :
    ((∃ t ∈ I, 0 ≤ height g (c t)) → (c '' I ∩ G).encard = 1) ∧
      ((¬ ∃ t ∈ I, 0 ≤ height g (c t)) → (c '' I ∩ G).encard = 0) := by
  constructor
  · rintro ⟨t₂, ht₂, h₂⟩
    obtain ⟨t₁, ht₁, h₁⟩ := hpast
    have h12 : t₁ ≤ t₂ := by
      by_contra h
      have := hG.le (hD ht₂) (hD ht₁) (hmono t₂ ht₂ t₁ ht₁ (not_le.1 h).le)
      linarith
    have hsub : Icc t₁ t₂ ⊆ I := hI.out ht₁ ht₂
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc h12
      (hG.cont.comp (hc.mono hsub) fun s hs => hD (hsub hs)) ⟨h₁.le, h₂⟩
    have key : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → height g (c a) = 0 → height g (c b) = 0 → c a = c b := by
      intro a ha b hb hab h1 h2
      by_contra hne
      have := hG.lt _ (hD ha) _ (hD hb) (hmono a ha b hb hab) hne
      rw [h1, h2] at this
      exact lt_irrefl _ this
    refine Set.encard_eq_one.2 ⟨c s, Set.eq_singleton_iff_unique_mem.2
      ⟨⟨⟨s, hsub hs, rfl⟩, (hG.mem_iff _).2 ⟨hD (hsub hs), hs0⟩⟩, ?_⟩⟩
    rintro _ ⟨⟨t, ht, rfl⟩, htG⟩
    have ht0 := ((hG.mem_iff _).1 htG).2
    rcases le_total t s with h | h
    · exact key t ht s (hsub hs) h ht0 hs0
    · exact (key s (hsub hs) t ht h hs0 ht0).symm
  · intro h
    refine Set.encard_eq_zero.2 (Set.eq_empty_of_forall_notMem ?_)
    rintro _ ⟨⟨t, ht, rfl⟩, htG⟩
    exact h ⟨t, ht, ((hG.mem_iff _).1 htG).2.ge⟩

open Classical in
/-- The count, for a spear and a blunt spear at once. -/
theorem IsSpearGraph.count (hG : IsSpearGraph S D G g v R) (hc : IsSpearCurve S c I)
    (hpast : ∃ t ∈ I, height g (c t) < 0) {s : WithTop E0} (hs : IsSup S c I s) :
    (c '' I ∩ G).encard =
      if s ∈ insert ⊤ ((↑) '' causality.Jplus ⊤ (G ∩ frontier S) : Set (WithTop E0))
        then 1 else 0 := by
  have hD : MapsTo c I D := fun t ht => ((hG.region.mem_iff _).1 (hc.mapsTo ht)).2
  obtain ⟨h1, h0⟩ := hG.encard_eq hc.curve.ordConnected (continuousOn_of_causalCurveIn hc.curve)
    hc.le hD hpast
  rcases hc.future hG.region with h | ⟨q, hq, hqR, hmax⟩
  · obtain rfl := hs.unique ((IsSup.top_iff_unbounded (S := S) hc.le).2 h)
    rw [if_pos (mem_insert _ _)]
    apply h1
    obtain ⟨t₀, ht₀⟩ := hc.curve.nonempty
    obtain ⟨B, hB⟩ := hG.bound _ (hD ht₀)
    obtain ⟨t, ht, hMt⟩ := h (max B ((c t₀).1 + 1))
    have ht₀t : t₀ ≤ t := by
      by_contra h'
      have := fst_le_of_le (hc.le t ht t₀ ht₀ (not_le.1 h').le)
      linarith [le_max_right B ((c t₀).1 + 1)]
    have := hB _ (hD ht) (rad_le_of_le (hc.le t₀ ht₀ t ht ht₀t))
    exact ⟨t, ht, by linarith [le_max_left B ((c t₀).1 + 1)]⟩
  · obtain rfl := hs.unique (isSup_of_greatest (S := S) hq hc.mapsTo hmax)
    obtain ⟨b, hb, rfl⟩ := hq
    have hiff : ((c b : E0) : WithTop E0) ∈
        insert ⊤ ((↑) '' causality.Jplus ⊤ (G ∩ frontier S) : Set (WithTop E0)) ↔
          ∃ t ∈ I, 0 ≤ height g (c t) := by
      rw [mem_insert_iff, WithTop.coe_injective.mem_set_image, hG.mem_Jplus_iff (hD hb) hqR]
      constructor
      · rintro (h | h)
        · exact absurd h WithTop.coe_ne_top
        · exact ⟨b, hb, h⟩
      · rintro ⟨t, ht, h⟩
        exact Or.inr (h.trans (hG.le (hD ht) (hD hb) (hmax t ht)))
    by_cases h : ∃ t ∈ I, 0 ≤ height g (c t)
    · rw [if_pos (hiff.2 h)]; exact h1 h
    · rw [if_neg (fun h' => h (hiff.1 h'))]; exact h0 h

/-- A piecewise spacelike graph over the disc, in a spear. -/
theorem isSpearGraph_disc (hR : 0 < R) (hg : IsPiecewiseSpacelikeGraph g (stripSet R))
    (hgc : ContinuousOn (height g) {x : E0 | rad x ≤ R}) (hS : discGraphSet g R ⊆ spear v R) :
    IsSpearGraph (spear v R) {x | rad x ≤ R} (discGraphSet g R) g v R := by
  have hd := isSpacelikeDiscGraph_of_piecewise hg hgc
  obtain ⟨B, hB⟩ := hd.exists_bound
  exact ⟨isSpearRegion_spear hR, fun _ => Iff.rfl, hS, hgc,
    fun x _ y hy h => hd.height_lt x y h hy,
    fun _ _ => ⟨B, fun y hy _ => hB y hy⟩⟩

/-- A piecewise spacelike graph over the punctured disc, in a blunt spear. -/
theorem isSpearGraph_punctured (hR : 0 < R) (hg : IsPiecewiseSpacelikeGraph g (stripSet R))
    (hS : graphSet g R ⊆ bspear v R) :
    IsSpearGraph (bspear v R) {x | 0 < rad x ∧ rad x ≤ R} (graphSet g R) g v R where
  region := isSpearRegion_bspear hR
  mem_iff _ := (and_assoc).symm
  subset := hS
  cont := continuousOn_height hg
  lt _ hx _ hy h hne := height_lt_of_le_piecewise hg h hx.1 hy.2 hne
  bound x hx := by
    obtain ⟨B, -, hB⟩ := exists_bound_annulus hg.continuousOn
      (fun n p => periodic_int hg.periodic n p.1 p.2) hx.1
    refine ⟨B, fun y hy hxy => ?_⟩
    have := (le_abs_self _).trans (hB (rad y, Complex.arg y.2) hxy hy.2)
    simp only [height, heightAt]
    linarith

/-- The head, `r < R`, is strictly below a graph over the disc that lies in the spear. -/
theorem head_below_disc (hR : 0 < R) (hg : IsPiecewiseSpacelikeGraph g (stripSet R))
    (hgc : ContinuousOn (height g) {x : E0 | rad x ≤ R}) (hS : discGraphSet g R ⊆ spear v R)
    {x : E0} (hx : x ∈ spearHead v R) (hxR : rad x < R) : height g x < 0 :=
  (isSpearGraph_disc hR hg hgc hS).head_below hxR.le hx.1 hxR

/-- The head, `0 < r < R`, is strictly below a graph over the punctured disc that lies in the blunt
spear. -/
theorem head_below_punctured (hR : 0 < R) (hg : IsPiecewiseSpacelikeGraph g (stripSet R))
    (hS : graphSet g R ⊆ bspear v R) {x : E0} (hx : x ∈ spearHead v R) (hx0 : 0 < rad x)
    (hxR : rad x < R) : height g x < 0 :=
  (isSpearGraph_punctured hR hg hS).head_below ⟨hx0, hxR.le⟩ hx.1 hxR

theorem past_disc (hR : 0 < R) (hg : IsPiecewiseSpacelikeGraph g (stripSet R))
    (hgc : ContinuousOn (height g) {x : E0 | rad x ≤ R}) (hS : discGraphSet g R ⊆ spear v R)
    (hc : IsSpearCurve (spear v R) c I) : ∃ t ∈ I, height g (c t) < 0 := by
  rcases hc.past (isSpearRegion_spear hR) with ⟨t, ht, h1, h2⟩ | ⟨q, hq, hq', -⟩
  · exact ⟨t, ht, head_below_disc hR hg hgc hS ⟨h1, h2.le⟩ h2⟩
  · exact absurd hq' hq

theorem past_punctured (hR : 0 < R) (hg : IsPiecewiseSpacelikeGraph g (stripSet R))
    (hlim : Tendsto g (comap Prod.fst (𝓝[>] 0)) atTop) (hS : graphSet g R ⊆ bspear v R)
    (hc : IsSpearCurve (bspear v R) c I) : ∃ t ∈ I, height g (c t) < 0 := by
  rcases hc.past (isSpearRegion_bspear hR) with ⟨t, ht, h1, h2⟩ | ⟨q, hq, hqR, hend⟩
  · exact ⟨t, ht, head_below_punctured hR hg hS ⟨h1, h2.le⟩ (hc.mapsTo ht).2.1 h2⟩
  · have hq0 : rad q = 0 := by
      by_contra h
      exact hq ⟨lt_of_le_of_ne (rad_nonneg q) (Ne.symm h), hqR⟩
    refine exists_height_neg_of_axis hlim hc.le (fun s hs => (hc.mapsTo hs).2) fun ε hε => ?_
    obtain ⟨t, ht, h⟩ := hend {x | rad x < ε}
      ((isOpen_lt continuous_rad continuous_const).mem_nhds (show rad q < ε by rw [hq0]; exact hε))
    exact ⟨t, ht, h t ht le_rfl⟩

open Classical in
/-- Lemma 2.9 (`btzlem:intersect_number_compact`, l.885–896), as printed. `S = {r ≤ R} ∩ J⁺(p)` is
the spear of vertex `p = (v, 0)`; `Σ ⊆ S` is the graph of `g` over the closed disc, spacelike by
pieces and continuous (axis included); `c` is a future causal curve in `S`, closed in `S`, whose
restriction to `Int(S)` is not empty and inextendible. Then `sup(c)` exists in `S ∪ {+∞}`, is
unique, and `|c ∩ Σ| = 1` if `sup(c) ∈ J⁺(C) ∪ {+∞}`, `0` otherwise, `C = Σ ∩ ∂S`. -/
theorem intersect_number_compact (hR : 0 < R) (hg : IsPiecewiseSpacelikeGraph g (stripSet R))
    (hgc : ContinuousOn (height g) {x : E0 | rad x ≤ R}) (hS : discGraphSet g R ⊆ spear v R)
    (hc : IsSpearCurve (spear v R) c I) :
    (∃! s, IsSup (spear v R) c I s) ∧ ∀ s, IsSup (spear v R) c I s →
      (c '' I ∩ discGraphSet g R).encard =
        if s ∈ insert ⊤ ((↑) '' causality.Jplus ⊤ (discGraphSet g R ∩ frontier (spear v R)) :
          Set (WithTop E0)) then 1 else 0 :=
  ⟨hc.existsUnique_sup (isSpearRegion_spear hR), fun _ hs =>
    (isSpearGraph_disc hR hg hgc hS).count hc (past_disc hR hg hgc hS hc) hs⟩

open Classical in
/-- Lemma 2.10 (`btzlem:intersect_number_complete`, l.897–908), as printed: the same for a blunt
spear `S*`, a graph `Σ* ⊆ S*` over the punctured disc, spacelike by pieces, with
`lim τ_{Σ*} = +∞` at the centre, and a curve `c*` of `S*`, whose past end may be on the singular
line. -/
theorem intersect_number_complete (hR : 0 < R) (hg : IsPiecewiseSpacelikeGraph g (stripSet R))
    (hlim : Tendsto g (comap Prod.fst (𝓝[>] 0)) atTop) (hS : graphSet g R ⊆ bspear v R)
    (hc : IsSpearCurve (bspear v R) c I) :
    (∃! s, IsSup (bspear v R) c I s) ∧ ∀ s, IsSup (bspear v R) c I s →
      (c '' I ∩ graphSet g R).encard =
        if s ∈ insert ⊤ ((↑) '' causality.Jplus ⊤ (graphSet g R ∩ frontier (bspear v R)) :
          Set (WithTop E0)) then 1 else 0 :=
  ⟨hc.existsUnique_sup (isSpearRegion_bspear hR), fun _ hs =>
    (isSpearGraph_punctured hR hg hS).count hc (past_punctured hR hg hlim hS hc) hs⟩

/-- Corollary 2.11 (`btzcor:intersect`, l.910–912), as printed: under the hypotheses of the two
lemmas, if `reg(c) = c*`, `reg(S) = S*` and `C = C*`, then `|c ∩ Σ| = |c* ∩ Σ*|`. The curves
`c`, `c*` have their own parameters; `reg` is the complement of the axis. -/
theorem cor_intersect_printed {gc gs : ℝ × ℝ → ℝ} {v' R' : ℝ} {c' : ℝ → E0} {I' : Set ℝ}
    (hR : 0 < R) (hgc : IsPiecewiseSpacelikeGraph gc (stripSet R))
    (hcont : ContinuousOn (height gc) {x : E0 | rad x ≤ R}) (hSc : discGraphSet gc R ⊆ spear v R)
    (hc : IsSpearCurve (spear v R) c I)
    (hR' : 0 < R') (hgs : IsPiecewiseSpacelikeGraph gs (stripSet R'))
    (hlim : Tendsto gs (comap Prod.fst (𝓝[>] 0)) atTop) (hSs : graphSet gs R' ⊆ bspear v' R')
    (hc' : IsSpearCurve (bspear v' R') c' I')
    (hregc : c '' I \ axis = c' '' I') (hregS : spear v R \ axis = bspear v' R')
    (hC : discGraphSet gc R ∩ frontier (spear v R) = graphSet gs R' ∩ frontier (bspear v' R')) :
    (c '' I ∩ discGraphSet gc R).encard = (c' '' I' ∩ graphSet gs R').encard := by
  classical
  rw [← bspear_eq_spear_diff_axis] at hregS
  obtain ⟨rfl, rfl⟩ := (bspear_eq_iff hR hR').1 hregS
  obtain ⟨-, h1⟩ := intersect_number_compact hR hgc hcont hSc hc
  obtain ⟨-, h2⟩ := intersect_number_complete hR hgs hlim hSs hc'
  suffices h : ∃ s, IsSup (spear v R) c I s ∧ IsSup (bspear v R) c' I' s by
    obtain ⟨s, hs, hs'⟩ := h
    rw [h1 s hs, h2 s hs', hC]
  rcases hc.future (isSpearRegion_spear hR) with h | ⟨q, hq, hqR, hmax⟩
  · refine ⟨⊤, (IsSup.top_iff_unbounded hc.le).2 h, (IsSup.top_iff_unbounded hc'.le).2 fun M => ?_⟩
    obtain ⟨t', ht'⟩ := hc'.curve.nonempty
    obtain ⟨⟨t₀, ht₀, e⟩, hax⟩ : c' t' ∈ c '' I \ axis := by rw [hregc]; exact ⟨t', ht', rfl⟩
    obtain ⟨t, ht, hMt⟩ := h (max M ((c t₀).1 + 1))
    have ht₀t : t₀ ≤ t := by
      by_contra h'
      have := fst_le_of_le (hc.le t ht t₀ ht₀ (not_le.1 h').le)
      linarith [le_max_right M ((c t₀).1 + 1)]
    have hr : 0 < rad (c t) := by
      rw [← e] at hax
      exact (rad_pos.2 hax).trans_le (rad_le_of_le (hc.le t₀ ht₀ t ht ht₀t))
    obtain ⟨u, hu, e'⟩ : c t ∈ c' '' I' := by rw [← hregc]; exact ⟨⟨t, ht, rfl⟩, rad_pos.1 hr⟩
    exact ⟨u, hu, by rw [e']; exact (le_max_left _ _).trans hMt⟩
  · refine ⟨q, isSup_of_greatest hq hc.mapsTo hmax, isSup_of_greatest ?_ hc'.mapsTo fun t ht => ?_⟩
    · rw [← hregc]; exact ⟨hq, rad_pos.1 (by rw [hqR]; exact hR)⟩
    · obtain ⟨⟨u, hu, e⟩, -⟩ : c' t ∈ c '' I \ axis := by rw [hregc]; exact ⟨t, ht, rfl⟩
      rw [← e]; exact hmax u hu

end Count

/-! ### §5 The forms with a last parameter, for strictly increasing curves -/

section Strict

variable {S D : Set E0} {g : ℝ × ℝ → ℝ} {c : ℝ → E0} {I : Set ℝ} {v R : ℝ}

/-- The curve of l.886 and l.898 for a parametrisation without constant stretches, « inextendible »
being said by the ends. -/
structure IsPrintedCurve (S : Set E0) (c : ℝ → E0) (I : Set ℝ) : Prop where
  ord : I.OrdConnected
  cont : ContinuousOn c I
  mono : ∀ s ∈ I, ∀ t ∈ I, s < t → Le (c s) (c t) ∧ c s ≠ c t
  maps : MapsTo c I S
  closed : ∃ K, IsClosed K ∧ c '' I = K ∩ S
  nonempty : (I ∩ c ⁻¹' interior S).Nonempty
  inex : ∀ q ∈ interior S, ¬ HasPastEnd c (I ∩ c ⁻¹' interior S) q ∧
    ¬ HasFutureEnd c (I ∩ c ⁻¹' interior S) q

/-- A continuous `≼`-increasing map on an interval is a causal curve of `𝔼₀`. -/
theorem causalCurveIn_of_mono {W : Opens E0} (hne : I.Nonempty) (hI : I.OrdConnected)
    (hc : ContinuousOn c I) (hmono : ∀ s ∈ I, ∀ t ∈ I, s < t → Le (c s) (c t))
    (hW : ∀ t ∈ I, c t ∈ W) : causality.CausalCurveIn W I c :=
  ⟨hne, hI, fun _ ha _ hb => causalCurveOn_of_curveOn (curveOn_of_continuousOn
    (hc.mono (hI.out ha hb)) (fun t ht => hW t (hI.out ha hb ht))
    fun s hs t ht h => hmono s (hI.out ha hb hs) t (hI.out ha hb ht) h)⟩

/-- The two forms of the hypotheses on `c`. -/
theorem IsPrintedCurve.isSpearCurve (hS : IsSpearRegion S D v R) (hc : IsPrintedCurve S c I) :
    IsSpearCurve S c I := by
  have hle : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → Le (c s) (c t) := by
    intro s hs t ht hst
    rcases hst.lt_or_eq with h | h
    · exact (hc.mono s hs t ht h).1
    · rw [h]; exact le_refl' _
  refine ⟨causalCurveIn_of_mono (hc.nonempty.mono inter_subset_left) hc.ord hc.cont
    (fun s hs t ht h => (hc.mono s hs t ht h).1) fun _ _ => trivial, hc.maps, ?_,
    inextensible_iff_no_end.2 ⟨causalCurveIn_of_mono hc.nonempty ?_ (hc.cont.mono inter_subset_left)
      (fun s hs t ht h => (hc.mono s hs.1 t ht.1 h).1) fun t ht => ht.2, hc.inex⟩⟩
  · obtain ⟨K, hK, e⟩ := hc.closed
    refine isClosed_induced_iff.2 ⟨K, hK, ?_⟩
    rw [e]
    ext x
    simp
  · refine ⟨fun a ha b hb t ht => ?_⟩
    have htI := hc.ord.out ha.1 hb.1 ht
    have h1 := (hS.mem_interior _).1 ha.2
    have h2 := (hS.mem_interior _).1 hb.2
    exact ⟨htI, (hS.mem_interior _).2 ⟨h1.1.trans_le (fcoord_le_of_le (hle a ha.1 t htI ht.1)),
      (rad_le_of_le (hle t htI b hb.1 ht.2)).trans_lt h2.2.1, ((hS.mem_iff _).1 (hc.maps htI)).2⟩⟩

open Classical in
theorem IsSpearGraph.ncard_eq {G : Set E0} (hG : IsSpearGraph S D G g v R)
    (hc : IsPrintedCurve S c I) (hpast : ∃ t ∈ I, height g (c t) < 0) :
    (c '' I ∩ G).ncard =
      if (∀ M : ℝ, ∃ t ∈ I, M ≤ (c t).1) ∨
          ∃ b ∈ I, (∀ t ∈ I, t ≤ b) ∧ ∃ y ∈ G, rad y = R ∧ Le y (c b)
        then 1 else 0 := by
  have hc' := hc.isSpearCurve hG.region
  rcases hc'.future hG.region with h | ⟨q, ⟨b, hb, rfl⟩, hqR, hmax⟩
  · rw [if_pos (Or.inl h), Set.ncard, hG.count hc' hpast ((IsSup.top_iff_unbounded hc'.le).2 h),
      if_pos (mem_insert _ _)]
    rfl
  · have hlast : ∀ t ∈ I, t ≤ b := by
      intro t ht
      by_contra hbt
      obtain ⟨h1, h2⟩ := hc.mono b hb t ht (not_le.1 hbt)
      have := fst_lt_of_le_of_ne h1 h2
      linarith [fst_le_of_le (hmax t ht)]
    have hiff : ((∀ M : ℝ, ∃ t ∈ I, M ≤ (c t).1) ∨
        ∃ b ∈ I, (∀ t ∈ I, t ≤ b) ∧ ∃ y ∈ G, rad y = R ∧ Le y (c b)) ↔
        ((c b : E0) : WithTop E0) ∈
          insert ⊤ ((↑) '' causality.Jplus ⊤ (G ∩ frontier S) : Set (WithTop E0)) := by
      rw [mem_insert_iff, WithTop.coe_injective.mem_set_image]
      constructor
      · rintro (h | ⟨b', hb', hlast', y, hy, hyR, hyb⟩)
        · obtain ⟨t, ht, h'⟩ := h ((c b).1 + 1)
          linarith [fst_le_of_le (hmax t ht)]
        · obtain rfl : b' = b := le_antisymm (hlast b' hb') (hlast' b hb)
          exact Or.inr ⟨y, ⟨hy, (hG.mem_frontier_iff hy).2 hyR⟩, le_top_iff.2 hyb⟩
      · rintro (h | ⟨y, ⟨hy, hyf⟩, hyb⟩)
        · exact absurd h WithTop.coe_ne_top
        · exact Or.inr ⟨b, hb, hlast, y, hy, (hG.mem_frontier_iff hy).1 hyf, le_top_iff.1 hyb⟩
    rw [Set.ncard, hG.count hc' hpast (isSup_of_greatest ⟨b, hb, rfl⟩ hc'.mapsTo hmax)]
    by_cases h : ((c b : E0) : WithTop E0) ∈
          insert ⊤ ((↑) '' causality.Jplus ⊤ (G ∩ frontier S) : Set (WithTop E0))
    · rw [if_pos h, if_pos (hiff.2 h)]; rfl
    · rw [if_neg h, if_neg (fun h' => h (hiff.1 h'))]; rfl

open Classical in
/-- Lemma 2.9, `sup(c)` read as the last point (`F_compact` of AUDIT-2 of T-btz-e0-six-rows). -/
theorem intersect_number_compact_last (hR : 0 < R)
    (hg : IsPiecewiseSpacelikeGraph g (stripSet R))
    (hgc : ContinuousOn (height g) {x : E0 | rad x ≤ R}) (hS : discGraphSet g R ⊆ spear v R)
    (hc : IsPrintedCurve (spear v R) c I) :
    (c '' I ∩ discGraphSet g R).ncard =
      if (∀ M : ℝ, ∃ t ∈ I, M ≤ (c t).1) ∨
          ∃ b ∈ I, (∀ t ∈ I, t ≤ b) ∧ ∃ y ∈ discGraphSet g R, rad y = R ∧ Le y (c b)
        then 1 else 0 :=
  (isSpearGraph_disc hR hg hgc hS).ncard_eq hc
    (past_disc hR hg hgc hS (hc.isSpearCurve (isSpearRegion_spear hR)))

open Classical in
/-- Lemma 2.10, `sup(c*)` read as the last point (`F_complete` of AUDIT-2 of T-btz-e0-six-rows). -/
theorem intersect_number_complete_last (hR : 0 < R)
    (hg : IsPiecewiseSpacelikeGraph g (stripSet R))
    (hlim : Tendsto g (comap Prod.fst (𝓝[>] 0)) atTop) (hS : graphSet g R ⊆ bspear v R)
    (hc : IsPrintedCurve (bspear v R) c I) :
    (c '' I ∩ graphSet g R).ncard =
      if (∀ M : ℝ, ∃ t ∈ I, M ≤ (c t).1) ∨
          ∃ b ∈ I, (∀ t ∈ I, t ≤ b) ∧ ∃ y ∈ graphSet g R, rad y = R ∧ Le y (c b)
        then 1 else 0 :=
  (isSpearGraph_punctured hR hg hS).ncard_eq hc
    (past_punctured hR hg hlim hS (hc.isSpearCurve (isSpearRegion_bspear hR)))

/-- Two graphs with the same values on `r = R` have the same circle `C`. -/
theorem rim_eq_of_rim {gc gs : ℝ × ℝ → ℝ} (hR : 0 < R)
    (hgc : IsPiecewiseSpacelikeGraph gc (stripSet R))
    (hcont : ContinuousOn (height gc) {x : E0 | rad x ≤ R}) (hSc : discGraphSet gc R ⊆ spear v R)
    (hgs : IsPiecewiseSpacelikeGraph gs (stripSet R)) (hSs : graphSet gs R ⊆ bspear v R)
    (hrim : ∀ θ, gc (R, θ) = gs (R, θ)) :
    discGraphSet gc R ∩ frontier (spear v R) = graphSet gs R ∩ frontier (bspear v R) := by
  have h1 := isSpearGraph_disc hR hgc hcont hSc
  have h2 := isSpearGraph_punctured hR hgs hSs
  have e : ∀ x : E0, rad x = R → height gc x = height gs x := fun x hx => by
    simp only [height, heightAt, hx, hrim]
  ext x
  constructor
  · rintro ⟨hx, hf⟩
    have hr := (h1.mem_frontier_iff hx).1 hf
    have hx' : x ∈ graphSet gs R := ⟨by rw [hr]; exact hR, hr.le, by rw [← e x hr]; exact hx.2⟩
    exact ⟨hx', (h2.mem_frontier_iff hx').2 hr⟩
  · rintro ⟨hx, hf⟩
    have hr := (h2.mem_frontier_iff hx).1 hf
    have hx' : x ∈ discGraphSet gc R := ⟨hr.le, by rw [e x hr]; exact hx.2.2⟩
    exact ⟨hx', (h1.mem_frontier_iff hx').2 hr⟩

/-- Corollary 2.11 with one parameter for `c` and `c* = reg(c)`, and `C = C*` said by the two
functions on `r = R` (`F_cor` of AUDIT-2 of T-btz-e0-six-rows). -/
theorem cor_intersect_last {gc gs : ℝ × ℝ → ℝ} (hR : 0 < R)
    (hgc : IsPiecewiseSpacelikeGraph gc (stripSet R))
    (hcont : ContinuousOn (height gc) {x : E0 | rad x ≤ R}) (hSc : discGraphSet gc R ⊆ spear v R)
    (hgs : IsPiecewiseSpacelikeGraph gs (stripSet R))
    (hlim : Tendsto gs (comap Prod.fst (𝓝[>] 0)) atTop) (hSs : graphSet gs R ⊆ bspear v R)
    (hrim : ∀ θ, gc (R, θ) = gs (R, θ)) (hc : IsPrintedCurve (spear v R) c I)
    (hc' : IsPrintedCurve (bspear v R) c {t ∈ I | 0 < rad (c t)}) :
    (c '' I ∩ discGraphSet gc R).ncard =
      (c '' {t ∈ I | 0 < rad (c t)} ∩ graphSet gs R).ncard := by
  refine congrArg ENat.toNat (cor_intersect_printed hR hgc hcont hSc
    (hc.isSpearCurve (isSpearRegion_spear hR)) hR hgs hlim hSs
    (hc'.isSpearCurve (isSpearRegion_bspear hR)) ?_ (bspear_eq_spear_diff_axis v R).symm
    (rim_eq_of_rim hR hgc hcont hSc hgs hSs hrim))
  ext x
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hx⟩; exact ⟨t, ⟨ht, rad_pos.2 hx⟩, rfl⟩
  · rintro ⟨t, ⟨ht, hr⟩, rfl⟩; exact ⟨⟨t, ht, rfl⟩, rad_pos.1 hr⟩

end Strict

/-! ### §6 An instance: graphs with a crease, a curve that follows the axis and leaves it -/

section Instance

/-- A graph over the disc of radius `1` with a crease on `r = 1/2`: `τ = |r − 1/2| / 4`. -/
noncomputable def creaseDisc (p : ℝ × ℝ) : ℝ := |p.1 - 1 / 2| / 4

/-- The same with the cusp `1/r − 1`: the same circle on `r = 1`, and `+∞` at the centre. -/
noncomputable def creaseCusp (p : ℝ × ℝ) : ℝ := (p.1⁻¹ - 1) + |p.1 - 1 / 2| / 4

/-- The curve: up the axis on `[-1, 0]`, then out to `r = 1/2`, then up the line `r = 1/2`. -/
noncomputable def bentCurve (t : ℝ) : E0 := (t, ((min (max t 0) (1 / 2) : ℝ) : ℂ))

/-- A curve from the vertex to the shaft, straight. -/
noncomputable def slantCurve (t : ℝ) : E0 := (t, ((4 / 3 * (t + 1) : ℝ) : ℂ))

/-- The first graph really has a crease. -/
theorem creaseDisc_crease (θ : ℝ) : ¬ DifferentiableAt ℝ creaseDisc (1 / 2, θ) := by
  intro h
  have h1 : DifferentiableAt ℝ (fun s : ℝ => creaseDisc (s + 1 / 2, θ)) 0 := by
    refine DifferentiableAt.comp (g := creaseDisc) (f := fun s : ℝ => (s + 1 / 2, θ)) 0 ?_ ?_
    · simpa using h
    · fun_prop
  refine not_differentiableAt_abs_zero ?_
  have h2 := h1.const_mul 4
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [creaseDisc]
  rw [add_sub_cancel_right]; ring

/-- So does the second. -/
theorem creaseCusp_crease (θ : ℝ) : ¬ DifferentiableAt ℝ creaseCusp (1 / 2, θ) := by
  intro h
  refine creaseDisc_crease θ ?_
  have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => p.1⁻¹ - 1) (1 / 2, θ) :=
    (differentiableAt_fst.inv (by norm_num)).sub_const 1
  refine (h.sub h1).congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
  simp [creaseCusp, creaseDisc]

/-- Pieces `r ≤ 1/2` and `1/2 ≤ r`. -/
theorem isPiecewise_of_two {g f₀ f₁ : ℝ × ℝ → ℝ} (hper : ∀ r θ, g (r, θ + 2 * π) = g (r, θ))
    (h₀ : ∀ p : ℝ × ℝ, p.1 ≤ 1 / 2 → g p = f₀ p) (h₁ : ∀ p : ℝ × ℝ, 1 / 2 ≤ p.1 → g p = f₁ p)
    (d₀ : ∀ p ∈ stripSet 1, ∃ L : ℝ × ℝ →L[ℝ] ℝ,
      HasFDerivAt f₀ L p ∧ 0 < spacelikeDelta (L (1, 0)) (L (0, 1)) p.1)
    (d₁ : ∀ p ∈ stripSet 1, ∃ L : ℝ × ℝ →L[ℝ] ℝ,
      HasFDerivAt f₁ L p ∧ 0 < spacelikeDelta (L (1, 0)) (L (0, 1)) p.1) :
    IsPiecewiseSpacelikeGraph g (stripSet 1) := by
  refine ⟨hper, Bool, fun i => if i then {p | 1 / 2 ≤ p.1} else {p | p.1 ≤ 1 / 2},
    fun i => if i then f₁ else f₀, ?_, ?_, fun p _ => ⟨univ, univ_mem, toFinite _⟩, ?_⟩
  · rintro (_ | _)
    · exact isClosed_le continuous_fst continuous_const
    · exact isClosed_le continuous_const continuous_fst
  · intro p _
    rcases le_total p.1 (1 / 2) with h | h
    · exact mem_iUnion.2 ⟨false, h⟩
    · exact mem_iUnion.2 ⟨true, h⟩
  · rintro (_ | _) p ⟨hp, hp'⟩
    · exact ⟨h₀ p hp, d₀ p hp'⟩
    · exact ⟨h₁ p hp, d₁ p hp'⟩

theorem isPiecewise_creaseDisc : IsPiecewiseSpacelikeGraph creaseDisc (stripSet 1) := by
  refine isPiecewise_of_two (f₀ := fun p => (1 / 2 - p.1) / 4) (f₁ := fun p => (p.1 - 1 / 2) / 4)
    (fun _ _ => rfl) (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_)
  · simp only [creaseDisc]; rw [abs_of_nonpos (by linarith)]; ring
  · simp only [creaseDisc]; rw [abs_of_nonneg (by linarith)]
  · refine ⟨_, ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_sub (1 / 2)).mul_const (4 : ℝ)⁻¹, ?_⟩
    norm_num [spacelikeDelta]
  · refine ⟨_, ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).sub_const (1 / 2)).mul_const (4 : ℝ)⁻¹, ?_⟩
    norm_num [spacelikeDelta]

theorem isPiecewise_creaseCusp : IsPiecewiseSpacelikeGraph creaseCusp (stripSet 1) := by
  have hinv : ∀ p : ℝ × ℝ, 0 < p.1 → HasFDerivAt (fun q : ℝ × ℝ => q.1⁻¹)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-(p.1 ^ 2)⁻¹)).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ)) p := fun p hp =>
    (hasDerivAt_inv hp.ne').hasFDerivAt.comp p hasFDerivAt_fst
  refine isPiecewise_of_two (f₀ := fun p => (p.1⁻¹ - 1) + (1 / 2 - p.1) * (4 : ℝ)⁻¹)
    (f₁ := fun p => (p.1⁻¹ - 1) + (p.1 - 1 / 2) * (4 : ℝ)⁻¹)
    (fun _ _ => rfl) (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_)
  · simp only [creaseCusp]; rw [abs_of_nonpos (by linarith)]; ring
  · simp only [creaseCusp]; rw [abs_of_nonneg (by linarith)]; ring
  · refine ⟨_, ((hinv p hp.1).sub_const 1).add
      (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_sub (1 / 2)).mul_const (4 : ℝ)⁻¹), ?_⟩
    have : 0 < (p.1 ^ 2)⁻¹ := by have := hp.1; positivity
    simp [spacelikeDelta]
    linarith
  · refine ⟨_, ((hinv p hp.1).sub_const 1).add
      (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).sub_const (1 / 2)).mul_const (4 : ℝ)⁻¹), ?_⟩
    have : 0 < (p.1 ^ 2)⁻¹ := by have := hp.1; positivity
    simp [spacelikeDelta]
    linarith

theorem continuous_height_creaseDisc : Continuous (height creaseDisc) := by
  have : height creaseDisc = fun x : E0 => x.1 - |rad x - 1 / 2| / 4 := rfl
  rw [this]
  exact continuous_fst.sub ((continuous_rad.sub continuous_const).abs.div_const 4)

theorem tendsto_creaseCusp : Tendsto creaseCusp (comap Prod.fst (𝓝[>] 0)) atTop := by
  have h : Tendsto (fun p : ℝ × ℝ => p.1⁻¹ + (-1)) (comap Prod.fst (𝓝[>] 0)) atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_inv_nhdsGT_zero.comp tendsto_comap)
  refine tendsto_atTop_mono (fun p => ?_) h
  have := abs_nonneg (p.1 - 1 / 2)
  simp only [creaseCusp]
  linarith

theorem creaseDisc_subset : discGraphSet creaseDisc 1 ⊆ spear (-1) 1 := by
  rintro x ⟨hr, hh⟩
  have := abs_nonneg (rad x - 1 / 2)
  simp only [height, heightAt, creaseDisc] at hh
  exact ⟨by simp only [fcoord]; linarith, hr⟩

theorem creaseCusp_subset : graphSet creaseCusp 1 ⊆ bspear (-1) 1 := by
  rintro x ⟨h0, hr, hh⟩
  have := abs_nonneg (rad x - 1 / 2)
  have h1 : 1 ≤ (rad x)⁻¹ := (one_le_inv₀ h0).2 hr
  simp only [height, heightAt, creaseCusp] at hh
  exact ⟨by simp only [fcoord]; linarith, h0, hr⟩

/-- Points of the half-plane `θ = 0`: `(τ, r) ≼ (τ', r')` if `0 ≤ r' − r ≤ 2(τ' − τ)`. -/
theorem le_radial {τ τ' r r' : ℝ} (hr : 0 ≤ r) (hrr : r ≤ r') (h : r' - r ≤ 2 * (τ' - τ)) :
    Le ((τ, (r : ℂ)) : E0) (τ', (r' : ℂ)) := by
  have e : ∀ (τ : ℝ) {r : ℝ}, 0 ≤ r → rad ((τ, (r : ℂ)) : E0) = r := fun τ r hr => by
    simp only [rad, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  have hr' := hr.trans hrr
  refine le_iff_closed.2 ⟨0, 0, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Polar; rw [e τ hr]; simp
  · unfold Polar; rw [e τ' hr']; simp
  · simp only; linarith
  · rw [e τ hr, e τ' hr']; exact hrr
  · rw [e τ hr, e τ' hr']
    simp only [sub_self]
    nlinarith

theorem rad_bent (t : ℝ) : rad (bentCurve t) = min (max t 0) (1 / 2) := by
  have : (0 : ℝ) ≤ min (max t 0) (1 / 2) := le_min (le_max_right _ _) (by norm_num)
  simp only [rad, bentCurve, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg this]

theorem bent_mono {s t : ℝ} (h : s < t) : Le (bentCurve s) (bentCurve t) ∧
    bentCurve s ≠ bentCurve t := by
  refine ⟨le_radial (le_min (le_max_right _ _) (by norm_num))
    (min_le_min_right _ (max_le_max_right _ h.le)) ?_, fun e => h.ne (congrArg Prod.fst e)⟩
  rcases le_total s 0 with h1 | h1 <;> rcases le_total t 0 with h2 | h2 <;>
    rcases le_total s (1 / 2) with h3 | h3 <;> rcases le_total t (1 / 2) with h4 | h4 <;>
    simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, h1, h2, h3, h4,
      (by norm_num : (0 : ℝ) ≤ 1 / 2)] <;> linarith

theorem continuous_bent : Continuous bentCurve := by unfold bentCurve; fun_prop

theorem fcoord_bent (t : ℝ) : fcoord (bentCurve t) = t - min (max t 0) (1 / 2) / 2 := by
  simp only [fcoord, rad_bent]; rfl

theorem bent_bounds (t : ℝ) : fcoord (bentCurve t) ≤ t ∧ (-1 ≤ t → -1 ≤ fcoord (bentCurve t)) ∧
    (-1 < t → -1 < fcoord (bentCurve t)) ∧ rad (bentCurve t) < 1 := by
  rw [fcoord_bent, rad_bent]
  have h0 : (0 : ℝ) ≤ min (max t 0) (1 / 2) := le_min (le_max_right _ _) (by norm_num)
  have h1 : min (max t 0) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have h2 : min (max t 0) (1 / 2) ≤ max t 0 := min_le_left _ _
  refine ⟨by linarith, fun h => ?_, fun h => ?_, by linarith⟩ <;>
    rcases le_total t 0 with h3 | h3 <;> simp only [max_eq_left, max_eq_right, h3] at h2 ⊢ <;>
    simp only [max_eq_left, max_eq_right, h3] at h0 h1 <;> linarith

/-- A curve whose image over `[a, +∞[` is that of a proper parametrisation by `τ`. -/
theorem isClosed_image_time {c : ℝ → E0} (hc : Continuous c) (hτ : ∀ t, (c t).1 = t) {J : Set ℝ}
    (hJ : IsClosed J) : IsClosed (c '' J) := by
  have e : c '' J = {x : E0 | x.1 ∈ J} ∩ {x | c x.1 = x} := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by rw [mem_setOf_eq, hτ]; exact ht, by rw [mem_setOf_eq, hτ]⟩
    · rintro ⟨h1, h2⟩; exact ⟨x.1, h1, h2⟩
  rw [e]
  exact (hJ.preimage continuous_fst).inter (isClosed_eq (hc.comp continuous_fst) continuous_id)

/-- The bent curve over `[-1, +∞[` has all the properties of the curve of Lemma 2.9, in the spear
of vertex `(-1, 0)` and radius `1`. -/
theorem isPrintedCurve_bent : IsPrintedCurve (spear (-1) 1) bentCurve (Ici (-1)) := by
  have hint : ∀ t, bentCurve t ∈ interior (spear (-1) 1) ↔ -1 < t := by
    intro t
    rw [interior_spear one_pos]
    obtain ⟨h1, -, h3, h4⟩ := bent_bounds t
    exact ⟨fun h => h.1.trans_le h1, fun h => ⟨h3 h, h4⟩⟩
  have hmap : MapsTo bentCurve (Ici (-1)) (spear (-1) 1) := fun t ht =>
    ⟨(bent_bounds t).2.1 ht, (bent_bounds t).2.2.2.le⟩
  refine ⟨ordConnected_Ici, continuous_bent.continuousOn, fun s _ t _ h => bent_mono h, hmap,
    ⟨_, isClosed_image_time continuous_bent (fun _ => rfl) isClosed_Ici,
      (inter_eq_left.2 (image_subset_iff.2 hmap)).symm⟩, ⟨0, by norm_num, (hint 0).2 (by norm_num)⟩,
    fun q hq => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [interior_spear one_pos] at hq
    obtain ⟨m, hm1, hm2⟩ := exists_between hq.1
    obtain ⟨t₀, ht₀, h'⟩ := h _ ((isOpen_lt continuous_const continuous_fcoord).mem_nhds hm2)
    have ht₀' := (hint t₀).1 ht₀.2
    have h1 : -1 < min t₀ m := lt_min ht₀' hm1
    have := h' (min t₀ m) ⟨h1.le, (hint _).2 h1⟩ (min_le_left _ _)
    have h2 : m < fcoord (bentCurve (min t₀ m)) := this
    linarith [(bent_bounds (min t₀ m)).1, min_le_right t₀ m]
  · obtain ⟨t₀, ht₀, h'⟩ := h _ ((isOpen_lt continuous_fst continuous_const).mem_nhds
      (show q.1 < q.1 + 1 by linarith))
    have ht₀' := (hint t₀).1 ht₀.2
    have h1 : -1 < max t₀ (q.1 + 1) := ht₀'.trans_le (le_max_left _ _)
    have : max t₀ (q.1 + 1) < q.1 + 1 := h' _ ⟨h1.le, (hint _).2 h1⟩ (le_max_left _ _)
    linarith [le_max_right t₀ (q.1 + 1)]

/-- Its regular part, over `]0, +∞[`, has those of the curve of Lemma 2.10: its past end is on the
singular line. -/
theorem isPrintedCurve_bent_reg :
    IsPrintedCurve (bspear (-1) 1) bentCurve {t ∈ Ici (-1) | 0 < rad (bentCurve t)} := by
  have hr : ∀ t, 0 < rad (bentCurve t) ↔ 0 < t := by
    intro t
    rw [rad_bent, lt_min_iff, lt_max_iff]
    simp
  have hJ : {t ∈ Ici (-1 : ℝ) | 0 < rad (bentCurve t)} = Ioi 0 := by
    ext t
    simp only [mem_setOf_eq, hr, mem_Ici, mem_Ioi]
    exact ⟨fun h => h.2, fun h => ⟨by linarith, h⟩⟩
  rw [hJ]
  have hint : ∀ t, bentCurve t ∈ interior (bspear (-1) 1) ↔ 0 < t := by
    intro t
    rw [interior_bspear one_pos]
    obtain ⟨-, -, h3, h4⟩ := bent_bounds t
    exact ⟨fun h => (hr t).1 h.2.1, fun h => ⟨h3 (by linarith), (hr t).2 h, h4⟩⟩
  have hmap : MapsTo bentCurve (Ioi 0) (bspear (-1) 1) := fun t ht =>
    interior_subset ((hint t).2 ht)
  refine ⟨ordConnected_Ioi, continuous_bent.continuousOn, fun s _ t _ h => bent_mono h, hmap,
    ⟨_, isClosed_image_time continuous_bent (fun _ => rfl) isClosed_Ici (J := Ici 0), ?_⟩,
    ⟨1, mem_Ioi.2 one_pos, (hint 1).2 one_pos⟩, fun q hq => ⟨fun h => ?_, fun h => ?_⟩⟩
  · ext x
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, mem_Ici.2 (le_of_lt ht), rfl⟩, hmap ht⟩
    · rintro ⟨⟨t, _, rfl⟩, hx⟩; exact ⟨t, (hr t).1 hx.2.1, rfl⟩
  · rw [interior_bspear one_pos] at hq
    obtain ⟨m, hm1, hm2⟩ := exists_between hq.2.1
    obtain ⟨t₀, ht₀, h'⟩ := h _ ((isOpen_lt continuous_const continuous_rad).mem_nhds hm2)
    have h1 : 0 < min t₀ m := lt_min ht₀.1 hm1
    have h2 : m < rad (bentCurve (min t₀ m)) := h' _ ⟨h1, (hint _).2 h1⟩ (min_le_left _ _)
    rw [rad_bent, max_eq_left h1.le] at h2
    linarith [min_le_left (min t₀ m) (1 / 2), min_le_right t₀ m]
  · obtain ⟨t₀, ht₀, h'⟩ := h _ ((isOpen_lt continuous_fst continuous_const).mem_nhds
      (show q.1 < q.1 + 1 by linarith))
    have h1 : 0 < max t₀ (q.1 + 1) := lt_of_lt_of_le ht₀.1 (le_max_left _ _)
    have : max t₀ (q.1 + 1) < q.1 + 1 := h' _ ⟨h1, (hint _).2 h1⟩ (le_max_left _ _)
    linarith [le_max_right t₀ (q.1 + 1)]

/-- All the hypotheses of the two lemmas and of the corollary hold at once, for graphs with a
crease and a curve that leaves the axis; both counts are `1`. -/
theorem crease_counts :
    (bentCurve '' Ici (-1) ∩ discGraphSet creaseDisc 1).encard = 1 ∧
      (bentCurve '' {t ∈ Ici (-1) | 0 < rad (bentCurve t)} ∩ graphSet creaseCusp 1).encard = 1 := by
  classical
  have hc := isPrintedCurve_bent.isSpearCurve (isSpearRegion_spear one_pos)
  have hc' := isPrintedCurve_bent_reg.isSpearCurve (isSpearRegion_bspear one_pos)
  have hsup : IsSup (spear (-1) 1) bentCurve (Ici (-1)) ⊤ :=
    (IsSup.top_iff_unbounded hc.le).2 fun M => ⟨max M (-1), mem_Ici.2 (le_max_right _ _), le_max_left _ _⟩
  have h1 := (intersect_number_compact one_pos isPiecewise_creaseDisc
    continuous_height_creaseDisc.continuousOn creaseDisc_subset hc).2 ⊤ hsup
  rw [if_pos (mem_insert _ _)] at h1
  refine ⟨h1, ?_⟩
  rw [← h1]
  refine (cor_intersect_printed one_pos isPiecewise_creaseDisc
    continuous_height_creaseDisc.continuousOn creaseDisc_subset hc one_pos isPiecewise_creaseCusp
    tendsto_creaseCusp creaseCusp_subset hc' ?_ (bspear_eq_spear_diff_axis _ _).symm
    (rim_eq_of_rim one_pos isPiecewise_creaseDisc continuous_height_creaseDisc.continuousOn
      creaseDisc_subset isPiecewise_creaseCusp creaseCusp_subset
      fun θ => by norm_num [creaseDisc, creaseCusp])).symm
  ext x
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hx⟩; exact ⟨t, ⟨ht, rad_pos.2 hx⟩, rfl⟩
  · rintro ⟨t, ⟨ht, hr⟩, rfl⟩; exact ⟨⟨t, ht, rfl⟩, rad_pos.1 hr⟩

/-- The slanted curve over `[-1, -1/4]`, from the vertex to the shaft, has the properties of the
curve of Lemma 2.9 too. -/
theorem isPrintedCurve_slant : IsPrintedCurve (spear (-1) 1) slantCurve (Icc (-1) (-1 / 4)) := by
  have hr : ∀ t, -1 ≤ t → rad (slantCurve t) = 4 / 3 * (t + 1) := fun t ht => by
    simp only [rad, slantCurve, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (by linarith)
  have hf : ∀ t, -1 ≤ t → fcoord (slantCurve t) = t - 2 / 3 * (t + 1) := fun t ht => by
    simp only [fcoord, hr t ht]; simp only [slantCurve]; ring
  have hcont : Continuous slantCurve := by unfold slantCurve; fun_prop
  have hint : ∀ t ∈ Icc (-1 : ℝ) (-1 / 4), slantCurve t ∈ interior (spear (-1) 1) ↔
      -1 < t ∧ t < -1 / 4 := by
    intro t ht
    rw [interior_spear one_pos, mem_setOf_eq, hf t ht.1, hr t ht.1]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hmap : MapsTo slantCurve (Icc (-1) (-1 / 4)) (spear (-1) 1) := fun t ht =>
    ⟨by rw [hf t ht.1]; linarith [ht.1], by rw [hr t ht.1]; linarith [ht.2]⟩
  refine ⟨ordConnected_Icc, hcont.continuousOn, fun s hs t _ h => ⟨le_radial (by linarith [hs.1])
      (by linarith) (by linarith), fun e => h.ne (congrArg Prod.fst e)⟩, hmap,
    ⟨_, isClosed_image_time hcont (fun _ => rfl) isClosed_Icc,
      (inter_eq_left.2 (image_subset_iff.2 hmap)).symm⟩,
    ⟨-1 / 2, by norm_num, (hint _ (by norm_num)).2 (by norm_num)⟩, fun q hq => ?_⟩
  rw [interior_spear one_pos] at hq
  constructor
  · intro h
    obtain ⟨m, hm1, hm2⟩ := exists_between hq.1
    obtain ⟨t₀, ht₀, h'⟩ := h _ ((isOpen_lt continuous_const continuous_fcoord).mem_nhds hm2)
    have ht₀' := (hint t₀ ht₀.1).1 ht₀.2
    have h1 : -1 < min t₀ m := lt_min ht₀'.1 hm1
    have h2 : min t₀ m < -1 / 4 := (min_le_left _ _).trans_lt ht₀'.2
    have h3 : m < fcoord (slantCurve (min t₀ m)) :=
      h' _ ⟨⟨h1.le, h2.le⟩, (hint _ ⟨h1.le, h2.le⟩).2 ⟨h1, h2⟩⟩ (min_le_left _ _)
    rw [hf _ h1.le] at h3
    linarith [min_le_right t₀ m]
  · intro h
    obtain ⟨m, hm1, hm2⟩ := exists_between hq.2
    obtain ⟨t₀, ht₀, h'⟩ := h _ ((isOpen_lt continuous_rad continuous_const).mem_nhds hm1)
    have ht₀' := (hint t₀ ht₀.1).1 ht₀.2
    have h1 : max t₀ (3 / 4 * m - 1) < -1 / 4 := max_lt ht₀'.2 (by linarith)
    have h2 : -1 < max t₀ (3 / 4 * m - 1) := ht₀'.1.trans_le (le_max_left _ _)
    have h3 : rad (slantCurve (max t₀ (3 / 4 * m - 1))) < m :=
      h' _ ⟨⟨h2.le, h1.le⟩, (hint _ ⟨h2.le, h1.le⟩).2 ⟨h2, h1⟩⟩ (le_max_left _ _)
    rw [hr _ h2.le] at h3
    linarith [le_max_right t₀ (3 / 4 * m - 1)]

/-- The other value occurs: the slanted curve ends on the shaft below the circle `C`, and does not
meet the graph. -/
theorem slant_count : (slantCurve '' Icc (-1) (-1 / 4) ∩ discGraphSet creaseDisc 1).ncard = 0 := by
  classical
  rw [intersect_number_compact_last one_pos isPiecewise_creaseDisc
    continuous_height_creaseDisc.continuousOn creaseDisc_subset isPrintedCurve_slant, if_neg]
  rintro (h | ⟨b, hb, -, y, hy, -, hyb⟩)
  · obtain ⟨t, ht, h'⟩ := h 0
    have : 0 ≤ t := h'
    linarith [ht.2]
  · have h1 : y.1 ≤ b := fst_le_of_le hyb
    have h2 := hy.2
    have := abs_nonneg (rad y - 1 / 2)
    simp only [height, heightAt, creaseDisc] at h2
    linarith [hb.2]

end Instance

end E0SpearCurves
end GX
