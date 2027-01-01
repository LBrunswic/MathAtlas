import GX.BTZ.EGeZeroAddParam
import GX.BTZ.EGeZeroBluntSpear
import GX.BTZ.SpearCurves
import Causal.NestedClosed.Curves
import Causal.Remarks.SingularLocallyClosed

/-!
# btz § 2.1, l.913: a causal curve of an `𝔼_{≥0}`-manifold in a spear neighbourhood satisfies the hypotheses of Lemmas 2.9 and 2.10

Target `T-btz-egezero-curve-spear` (`roadmap/roadmap.toml`). `papers/btz/legacy/labeled/BTZ_1.tex`, l.913–915. 0 `sorry`, standard axioms. Row
`btzrem:curve_spear` is certified in `GX/BTZ/EGeZeroCurveArcs.lean`: the sentence is false as printed, and « that meet `Int(S)` » is added (DEC-392).

> The hypotheses on the causal curve $c$ in the previous Lemmas may seem tedious but notice that they are satisfied by the connected components of the
> intersection of an inextendible causal curve of some $\mass{\geq0}$-manifold $M$ with some (blunt) spear neighborhood $\S$ in $M$. (l.913–914)

* **With « that meet `Int(S)` »** it is true: `btzrem_curve_spear` for a spear neighbourhood, `btzrem_curve_spear_blunt` for a blunt one, `M` globally
  hyperbolic; `btzrem_curve_spear_nbhd`, the two for the definitions of l.611 and l.621. For every `M`, `GX/BTZ/EGeZeroCurveArcs.lean`.
* **As printed** it is false, for spears and for blunt spears, in globally hyperbolic manifolds: `exists_printed_false`; for spears in `𝔼₀` itself,
  connected: `exists_printed_false_e0`. In `𝔼₀` the null line `r = R`,
  `θ = 0` is inextendible; it meets the spear of radius `R` in a half-line of the shaft, which does not enter `Int(S)`.
* **Nothing else is missing** when the components are the arcs of `c` in `S`: `isSpearCurve_spear_iff`, `isSpearCurve_bspear_iff`: an arc satisfies the
  hypotheses if and only if it meets `Int(S)`. The components of the **set** `c ∩ S` are these arcs if `M` is strongly causal (`image_component`).

## Hypothesis checklist

| paper | here |
|---|---|
| « some `𝔼_{≥0}`-manifold `M` » | ✓ `IsSpacetime C`, massive particles included, not asked connected. ⚠ `M` globally hyperbolic in `btzrem_curve_spear`, which l.913 does not say (DEC-125 (d)); strongly causal is enough (`btzrem_curve_spear_of_stronglyCausal`), and nothing for the arcs, see below |
| « some spear neighborhood `S` in `M` » | ✓ any singular isomorphism `φ : U → J⁺((v,0,0)) ∩ {r ≤ R}`, `R > 0`, with nothing asked on the boundary of `U`; all the isomorphisms of l.611–617 are (`IsSpearNbhd.iso`, DEC-361). `φ⁻¹` is not asked to extend |
| « blunt », l.621 | ✓ any singular isomorphism `φ : U → reg(J⁺((v,0,0)) ∩ {r ≤ R})`, `U` without BTZ point; l.621 is for an `𝔼_{>0}`-manifold, l.913 says « `𝔼_{≥0}` »: for these, `U* = reg_{>0}(U)` |
| « inextendible causal curve » | ✓ `Inextensible ⊤ I c`: no causal curve strictly extends it (DEC-11, DEC-13), `I` any interval, constant pieces allowed; future, as l.886 asks |
| « the connected components of the intersection » | ✓ the components of the set `c ∩ U` in `M`; each is the arc of `c` over a component of `{t : c(t) ∈ U}`, `M` being strongly causal (`image_component`) |
| « The hypotheses […] in the previous Lemmas » | ✓ `GX.E0SpearCurves.IsSpearCurve` (DEC-360) for `φ ∘ c`: a causal curve of `𝔼₀`, in `S`, closed in `S`, whose restriction to `Int(S)` is not empty and is inextendible in `Int(S)` |

**No condition on `M` is needed for the arcs.** `isSpearCurve_spear_iff`, `isSpearCurve_bspear_iff` are for every `𝔼_{≥0}`-manifold, causal or not, a
causal curve without end in `U` (`NoEndIn`: it tends to no point of `U` at an end of its interval) and the components in the parameter. In a causal `M` an
inextensible curve has no end in `M` (`noEnd_of_inextensible`). If `M` is not causal it can have one: by hand, in the quotient of `𝔼₀` by `τ ↦ τ + 1` the
curve over `[0, +∞[` that goes round the closed BTZ line has a first point and is not extensible; but no end in `U` (`GX/BTZ/EGeZeroCurveArcs.lean`).
Strong causality is used for `image_component`. If `M` is not causal, `c` can cross itself in `Int(U)`; the two arcs are then in one component of the set
`c ∩ U`, which is not a causal curve of `𝔼₀` (by hand: remove from `𝔼₀` two small space-like discs, one below the head, the other after the shaft, and glue
their sides crosswise).

## The proof

1. `IsCoord.extendsAt_reg`, `.extendsAt_axis`: near a point `x ∈ U` that is regular in `M`, or on the axis, `φ` is on `U` the restriction of a chart of
   `M` into `𝔼₀`: `Int(U)` is dense in `U` and small balls cut it along a connected set, on which two flat charts differ by one isometry; on the axis,
   Proposition l.378. There `φ ∘ c` is causal.
2. A point `x ∈ U` off the axis is regular, if `φ(x)` is not on the rim `r = R` of the head. Not massive (`.notMem_singType_pos`): if `τ − r/2 > v` at
   `φ(x)`, a point `y ≪ x` near `x` is below a point of `Int(U)`, and the curve from `y`, read backwards, cannot leave `Int(U)`; so `Int(U)` would
   contain the massive points under `x`. If `r < R`, the same with the future. Not of type `0` (`.notMem_singType_zero`): the null ray of the head from
   the vertex to `x` would have a first BTZ point, with regular points in its past.
3. `.le_of_meets`: from a point in `Int(U)`, `τ − r/2` does not decrease along `c` and `r` does not increase backwards; so `c` does not meet the rim, and
   `φ ∘ c` is causal on the whole component. A massive point on the rim is not excluded, and is not met.
4. `.isSpearCurve`: a limit of `φ ∘ c` in `S` is on the curve, and an end in `Int(S)` would be an end of `c` in `M`.

## SCOPE (disclosed)

* A component that does not meet `Int(S)` does not satisfy the hypothesis on `Int(S)` (`isSpearCurve_false_of_disjoint`); what such a
  component is, is not described.
* In `exists_instance` the manifold is `𝔼_α ⊔ 𝔼₀`, not connected, and the curves are in `𝔼₀`; `exists_printed_false_e0` is for spears only; no instance with a massive point on the rim is given.
* For an `M` that is causal and not strongly causal, the components of the set `c ∩ U` are not compared with those in the parameter.
* `interior_eq_pull` is from the first audit of `GX/BTZ/EGeZeroSpears.lean`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at the `Causal` pin `337f2ca4`.
-/

namespace GX

open Set Filter Topology Function TopologicalSpace
open scoped Real

namespace EGeZeroCurveSpear

open EGeZeroBridge EGeZeroCausality EGeZeroSpears IsomFamily SingSubmanifold

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2

/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

universe u

attribute [local instance] causalStr

/-! ## 1. Causal curves read in charts, and curves without an end -/

section Curves

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}

/-- **A chart into `𝔼₀` is an isomorphism for the relations**, on every open subset of its source. -/
theorem le_iff_of_chart (h : IsSpacetime C) {e : OpenPartialHomeomorph M (ℝ × ℂ)} (he : IsEChart none e) {U : Opens M}
    (hU : (U : Set M) ⊆ e.source) : ∃ V : Opens E0, (V : Set E0) = e '' U ∧
      ∀ x ∈ U, ∀ y ∈ U, (C.le U x y ↔ E0.causality.le V (e x) (e y)) := by
  by_cases hne : e.source.Nonempty
  swap
  · refine ⟨⊥, ?_, fun x hx => absurd ⟨x, hU hx⟩ hne⟩
    rw [show (U : Set M) = ∅ from eq_empty_of_subset_empty (hU.trans (not_nonempty_iff_eq_empty.1 hne).le)]; simp
  obtain ⟨e₁, he₁, hs, h1⟩ := exists_isAEChart he hne
  obtain ⟨C', hC', huniq, -⟩ := Causal.EModelsBPrime.massA_singular_all (isEManifold_nonneg_iff.1 h.isEManifold)
  obtain rfl := huniq C h.absolutelyMinimal (isNatural_iff.1 h.isNatural)
  have hUs : U ≤ Causal.chartSource e₁ := fun x hx => by
    show x ∈ e₁.source
    rw [hs]; exact hU hx
  have h3 : ∀ x ∈ U, e₁ x = e x := fun x hx => by rw [h1 x (hU hx)]; exact co.apply_symm_apply _
  refine ⟨Causal.chartImage e₁ U, ?_, fun x hx y hy => ?_⟩
  · rw [Causal.coe_chartImage_of_le hUs]
    exact image_congr h3
  · have h4 := (hC'.2.1 none e₁ he₁ U hUs x hx y hy).1
    rw [h3 x hx, h3 y hy] at h4
    exact h4

/-- **A path that is a causal curve of `𝔼₀` in charts is a causal curve.** -/
theorem causalCurveOn_of_charts (h : IsSpacetime C) {γ : ℝ → M} {ρ : ℝ → E0} {a b : ℝ} (hρ : E0.causality.CausalCurveOn ⊤ ρ a b)
    (hloc : ∀ t ∈ Icc a b, ∃ e : OpenPartialHomeomorph M (ℝ × ℂ), IsEChart none e ∧ γ t ∈ e.source ∧
      ∀ᶠ s in 𝓝[Icc a b] t, γ s ∈ e.source ∧ e (γ s) = ρ s) : C.CausalCurveOn ⊤ γ a b := by
  refine ⟨fun _ _ => trivial, fun t ht N _ htN => ?_⟩
  obtain ⟨e, he, hte, hev⟩ := hloc t ht
  set U : Opens M := N ⊓ ⟨e.source, e.open_source⟩ with hU
  have hUs : (U : Set M) ⊆ e.source := fun x hx => hx.2
  obtain ⟨V, hV, hiff⟩ := le_iff_of_chart h he hUs
  have hρt : e (γ t) = ρ t := (hev.self_of_nhdsWithin ht).2
  have htV : ρ t ∈ V := by
    rw [← SetLike.mem_coe, hV, ← hρt]; exact ⟨_, ⟨htN, hte⟩, rfl⟩
  obtain ⟨l, r, hl, hr, hrel⟩ := hρ.rel t ht V le_top htV
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have hin : ∀ s ∈ Icc a b, t - ε < s → s < t + ε → ρ s ∈ V → γ s ∈ U ∧ e (γ s) = ρ s := fun s hs h1 h2 hsV => by
    obtain ⟨h3, h4⟩ := hball ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith, hs⟩
    rw [← SetLike.mem_coe, hV] at hsV
    obtain ⟨m, hm, hme⟩ := hsV
    rw [← h4] at hme
    rw [← e.injOn (hUs hm) h3 hme]
    exact ⟨hm, by rw [hme, h4]⟩
  refine ⟨max l (t - ε), min r (t + ε), max_lt hl (by linarith), lt_min hr (by linarith), fun s hs s' hs' h1 h2 h3 => ?_⟩
  have h4 := hrel s hs s' hs' ((le_max_left _ _).trans_lt h1) h2 (h3.trans_le (min_le_left _ _))
  have h1' := (le_max_right _ _).trans_lt h1
  have h3' := h3.trans_le (min_le_right _ _)
  obtain ⟨a1, a2⟩ := hin s hs h1' (h2.trans h3') (E0.causality.le_mem_left h4)
  obtain ⟨b1, b2⟩ := hin s' hs' (h1'.trans h2) h3' (E0.causality.le_mem_right h4)
  exact C.le_mono inf_le_left ((hiff _ a1 _ b1).2 (by rw [a2, b2]; exact h4))

/-- Limits of related pairs near a point are related nearby, in every `𝔼_{≥0}`-manifold. -/
theorem localLimitsAt (h : IsSpacetime C) (p : M) : Causal.NestedClosed.LocalLimitsAt C ⊤ p := fun N _ hp => by
  obtain ⟨U, hpU, hUN, hU⟩ := Causal.SingularLocallyClosed.exists_opens_closure_le (isNatural_iff.1 h.isNatural) p (N.isOpen.mem_nhds hp)
  exact ⟨U, hpU, fun z hz => C.le_mono hUN (hU hz)⟩

/-- **A curve with a point added at its future end**: if `γ` is a causal curve on `[a, b[` and is continuous at `b`, `γ a ≤ γ b`. -/
theorem le_of_limit (h : IsSpacetime C) {γ : ℝ → M} {a b : ℝ} (hab : a < b) (hγ : ∀ t, a ≤ t → t < b → C.CausalCurveOn ⊤ γ a t)
    (hc : ContinuousWithinAt γ (Ico a b) b) : C.le ⊤ (γ a) (γ b) := by
  have h1 : C.CausalCurveIn ⊤ (Ico a b) γ := ⟨⟨a, le_rfl, hab⟩, ordConnected_Ico, fun s hs t ht =>
    Causal.CurveOn.restrict (hγ t ht.1 ht.2) hs.1 le_rfl le_rfl fun _ _ => trivial⟩
  have h2 : insert b (Ico a b) = Icc a b := by rw [insert_eq, union_comm]; exact Ico_union_right hab.le
  have h3 := Causal.NestedClosed.causalCurveIn_of_insert_sup h1 (fun s hs => hs.2) (by rw [h2]; exact ordConnected_Icc) trivial hc
    (localLimitsAt h _)
  exact h3.le_of_le (Or.inr ⟨le_rfl, hab⟩) (Or.inl rfl) hab.le

/-- `q` is a past end point of `c` over `I`: `c` tends to `q` at the lower end of `I`, the first point if there is one. The definition of
`GX.E0SpearCurves.HasPastEnd`, in any universe. -/
def HasPastEnd {X : Type u} [TopologicalSpace X] (c : ℝ → X) (I : Set ℝ) (q : X) : Prop := ∀ N ∈ 𝓝 q, ∃ t₀ ∈ I, ∀ t ∈ I, t ≤ t₀ → c t ∈ N

/-- `q` is a future end point of `c` over `I`. -/
def HasFutureEnd {X : Type u} [TopologicalSpace X] (c : ℝ → X) (I : Set ℝ) (q : X) : Prop := ∀ N ∈ 𝓝 q, ∃ t₀ ∈ I, ∀ t ∈ I, t₀ ≤ t → c t ∈ N

/-- **`c` has no end point in `A`**: it does not tend to a point of `A` at an end of its interval of parameters. -/
def NoEndIn {X : Type u} [TopologicalSpace X] (c : ℝ → X) (I : Set ℝ) (A : Set X) : Prop := ∀ q ∈ A, ¬ HasPastEnd c I q ∧ ¬ HasFutureEnd c I q

/-- **`c` has no end point in `M`**: it does not tend to a point of `M` at an end of its interval of parameters. -/
def NoEnd (c : ℝ → M) (I : Set ℝ) : Prop := ∀ q : M, ¬ HasPastEnd c I q ∧ ¬ HasFutureEnd c I q

omit [SingularGXStructure 𝐆 𝐗 M] in
theorem NoEnd.noEndIn {c : ℝ → M} {I : Set ℝ} (h : NoEnd c I) (A : Set M) : NoEndIn c I A := fun q _ => h q

omit [SingularGXStructure 𝐆 𝐗 M] in
/-- A causal curve with a future end point is extensible: in a causal space where limits of related pairs are related nearby. -/
theorem extensible_of_hasFutureEnd [T2Space M] (hcaus : C.IsCausal) (hL : ∀ p, Causal.NestedClosed.LocalLimitsAt C ⊤ p)
    (hC : C.CausallyArcConnected) (hE : ∀ p, C.Jplus ⊤ {p} ≠ {p}) {c : ℝ → M} {I : Set ℝ} (hc : C.CausalCurveIn ⊤ I c) {q : M}
    (hq : HasFutureEnd c I q) : C.Extensible ⊤ I c := by
  have hcausW : ∀ ⦃x y : M⦄, C.le ⊤ x y → C.le ⊤ y x → x = y := hcaus
  obtain ⟨y, hyne, hqy⟩ := Causal.Causality.noFutureEndpoint_iff.1 hE q
  obtain ⟨σ, hσ, hσ0, hσ1⟩ := (hC ⊤ le_rfl q y).1.1 hqy
  by_cases hmax : ∃ b, IsGreatest I b
  · obtain ⟨b, hb⟩ := hmax
    have hcb : c b = q := by
      by_contra hne
      obtain ⟨O, O', hO, hO', h1, h2, h3⟩ := t2_separation hne
      obtain ⟨t₀, ht₀, h4⟩ := hq O' (hO'.mem_nhds h2)
      exact h3.le_bot ⟨h1, h4 b hb.1 (hb.2 ht₀)⟩
    exact (Causal.NestedClosed.futureExtensible_of_isGreatest hcausW hc hb zero_le_one hσ (by rw [hσ0, hcb]) (by rw [hσ1, hcb]; exact hyne)).extensible
  have htan : ∀ t, Real.tan (Real.arctan t) = t := Real.tan_arctan
  set J₁ := Real.arctan '' I with hJ₁
  have hsub : J₁ ⊆ Ioo (-(π / 2)) (π / 2) := by
    rintro _ ⟨t, -, rfl⟩
    exact ⟨Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t⟩
  have hmaps : MapsTo Real.tan J₁ I := by rintro _ ⟨t, ht, rfl⟩; rw [htan]; exact ht
  have hoc : J₁.OrdConnected := isPreconnected_iff_ordConnected.1
    (hc.ordConnected.isPreconnected.image _ Real.continuous_arctan.continuousOn)
  have hdc : C.CausalCurveIn ⊤ J₁ (c ∘ Real.tan) :=
    hc.comp (hc.nonempty.image _) hoc (Real.strictMonoOn_tan.mono hsub) (Real.continuousOn_tan_Ioo.mono hsub) hmaps
  have hbdd : BddAbove J₁ := ⟨π / 2, fun x hx => (hsub hx).2.le⟩
  set s₀ := sSup J₁ with hs₀
  have hnot : s₀ ∉ J₁ := by
    rintro ⟨b, hb, e⟩
    refine hmax ⟨b, hb, fun t ht => ?_⟩
    have := le_csSup hbdd ⟨t, ht, rfl⟩
    rw [← hs₀, ← e] at this
    exact Real.arctan_strictMono.le_iff_le.1 this
  have hlt : ∀ t ∈ J₁, t < s₀ := fun t ht => lt_of_le_of_ne (le_csSup hbdd ht) fun e => hnot (e ▸ ht)
  have hins : (insert s₀ J₁).OrdConnected := by
    refine ⟨fun x hx y hy z hz => ?_⟩
    have hz₀ : z ≤ s₀ := by
      rcases hy with rfl | hy
      · exact hz.2
      · exact hz.2.trans (hlt y hy).le
    rcases hz₀.eq_or_lt with h | h
    · exact Or.inl h
    have hxJ : x ∈ J₁ := hx.resolve_left fun hx => absurd (hx ▸ hz.1) (not_le.2 h)
    obtain ⟨j, hj, hzj⟩ := exists_lt_of_lt_csSup hdc.nonempty h
    exact Or.inr (hoc.out hxJ hj ⟨hz.1, hzj.le⟩)
  set d : ℝ → M := Function.update (c ∘ Real.tan) s₀ q with hd
  have hdJ : ∀ s ∈ J₁, d s = c (Real.tan s) := fun s hs => Function.update_of_ne (hlt s hs).ne _ _
  have hd₀ : d s₀ = q := Function.update_self _ _ _
  have hdc' : C.CausalCurveIn ⊤ J₁ d := ⟨hdc.nonempty, hoc, fun a ha b hb =>
    Causal.CurveOn.congr (hdc.curve a ha b hb) fun t ht => (hdJ t (hoc.out ha hb ht)).symm⟩
  have hcont : ContinuousWithinAt d J₁ s₀ := by
    intro N hN
    rw [hd₀] at hN
    obtain ⟨t₀, ht₀, h'⟩ := hq N hN
    rw [mem_map]
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (hlt _ ⟨t₀, ht₀, rfl⟩))] with s hs h2
    obtain ⟨w, hw, rfl⟩ := hs
    show d (Real.arctan w) ∈ N
    rw [hdJ _ ⟨w, hw, rfl⟩, htan]
    exact h' w hw (Real.arctan_strictMono.lt_iff_lt.1 h2).le
  have h3 := Causal.NestedClosed.causalCurveIn_of_insert_sup hdc' hlt hins trivial hcont (hL _)
  obtain ⟨I'', d', hd', ⟨ψ, hψ, hψm, -, hψe, hψi⟩, ⟨r, hr, hrn⟩⟩ := Causal.NestedClosed.futureExtensible_of_isGreatest hcausW h3
    ⟨mem_insert _ _, fun s hs => hs.elim le_of_eq fun hs => (hlt s hs).le⟩ zero_le_one hσ (by rw [hσ0, hd₀]) (by rw [hσ1, hd₀]; exact hyne)
  have hin : ∀ t ∈ I, Real.arctan t ∈ insert s₀ J₁ := fun t ht => Or.inr ⟨t, ht, rfl⟩
  refine ⟨I'', d', hd', ⟨fun t => ψ (Real.arctan t), fun s hs t ht hst => hψ (hin s hs) (hin t ht) (Real.arctan_strictMono hst),
    fun t ht => hψm (hin t ht), ⟨?_⟩, fun t ht => ?_⟩, ⟨r, hr, fun t ht hrt => ?_⟩⟩
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ z hz
    obtain ⟨w, hw, rfl⟩ := hψi _ (hin t ht) z (hd'.ordConnected.out (hψm (hin s hs)) (hψm (hin t ht)) hz) hz.2
    have h5 : w ≤ Real.arctan t := (hψ.le_iff_le hw (hin t ht)).1 hz.2
    rcases hw with rfl | ⟨w, hw, rfl⟩
    · exact absurd h5 (not_le.2 (hlt _ ⟨t, ht, rfl⟩))
    · exact ⟨w, hw, rfl⟩
  · show d' (ψ (Real.arctan t)) = c t
    rw [hψe _ (hin t ht), hdJ _ ⟨t, ht, rfl⟩, htan]
  · refine hrn _ (hin t ht) ?_
    rw [hrt, hdJ _ ⟨t, ht, rfl⟩, htan]

/-- **In a causal `𝔼_{≥0}`-manifold an inextensible causal curve has no end point.** -/
theorem noEnd_of_inextensible (h : IsSpacetime C) (hcaus : C.IsCausal) {c : ℝ → M} {I : Set ℝ} (hc : C.Inextensible ⊤ I c) : NoEnd c I := by
  haveI := h.t2
  have hS := singularFlatAxioms h
  refine fun q => ⟨fun hq => ?_, fun hq => hc.2 (extensible_of_hasFutureEnd hcaus (localLimitsAt h) hS.causallyArcConnected hS.Jplus_ne_singleton hc.1 hq)⟩
  refine hc.dual_reverse.2 (extensible_of_hasFutureEnd (Causal.Causality.dual_isCausal.2 hcaus) (fun p => (localLimitsAt h p).dual)
    (Causal.Causality.dual_causallyArcConnectedOn.2 hS.causallyArcConnected) hS.Jminus_ne_singleton hc.1.reverse (q := q) ?_)
  intro N hN
  obtain ⟨t₀, ht₀, h'⟩ := hq N hN
  exact ⟨-t₀, by simpa using ht₀, fun t ht htt => h' (-t) ht (by linarith)⟩

end Curves

/-! ## 2. The coordinate of a spear neighbourhood, a blunt one or not -/

section Region

/-- What the proofs use of the shape of `S`, the spear `J⁺((v, 0)) ∩ {r ≤ R}` of `𝔼₀` or the blunt spear: near each of its points `S` has small
open sets whose trace on `Int(S)` is connected, `Int(S)` is dense in `S`, and `S` is closed off the axis. -/
structure IsGoodRegion (S D : Set E0) (v R : ℝ) : Prop where
  pos : 0 < R
  region : E0SpearCurves.IsSpearRegion S D v R
  closed : ∀ z, v ≤ E0.fcoord z → E0.rad z ≤ R → 0 < E0.rad z → z ∈ S
  axis : ∀ z ∈ S, E0.rad z = 0 → S = E0Spear.spear v R
  small : ∀ x ∈ S, ∀ N ∈ 𝓝 x, ∃ B, IsOpen B ∧ x ∈ B ∧ B ⊆ N ∧ IsPreconnected (B ∩ interior S)
  dense : S ⊆ closure (interior S)

/-- `K ∩ O`, `K` convex with non-empty interior, `O` open: small balls cut the interior along a connected set, and the interior is dense. -/
theorem small_of_convex {K O : Set (ℝ × ℂ)} (hK : Convex ℝ K) (hne : (interior K).Nonempty) (hO : IsOpen O) :
    (∀ x ∈ K ∩ O, ∀ N ∈ 𝓝 x, ∃ B, IsOpen B ∧ x ∈ B ∧ B ⊆ N ∧ IsPreconnected (B ∩ interior (K ∩ O))) ∧ K ∩ O ⊆ closure (interior (K ∩ O)) := by
  constructor
  · intro x hx N hN
    obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 (inter_mem hN (hO.mem_nhds hx.2))
    refine ⟨Metric.ball x r, Metric.isOpen_ball, Metric.mem_ball_self hr, fun y hy => (hrN hy).1, ?_⟩
    have h1 : Metric.ball x r ∩ interior (K ∩ O) = Metric.ball x r ∩ interior K := by
      rw [interior_inter, hO.interior_eq]
      ext y
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, (hrN h.1).2⟩⟩
    rw [h1]
    exact ((convex_ball _ _).inter hK.interior).isPreconnected
  · rintro x ⟨hxK, hxO⟩
    have h1 : x ∈ closure (interior K) := by
      rw [hK.closure_interior_eq_closure_of_nonempty_interior hne]; exact subset_closure hxK
    rw [interior_inter, hO.interior_eq, inter_comm]
    exact hO.inter_closure ⟨hxO, h1⟩

/-- The same through a homeomorphism. -/
theorem small_of_homeo (k : E0 ≃ₜ ℝ × ℂ) {S : Set E0} {K O : Set (ℝ × ℂ)} (hS : S = k ⁻¹' (K ∩ O)) (hK : Convex ℝ K)
    (hne : (interior K).Nonempty) (hO : IsOpen O) :
    (∀ x ∈ S, ∀ N ∈ 𝓝 x, ∃ B, IsOpen B ∧ x ∈ B ∧ B ⊆ N ∧ IsPreconnected (B ∩ interior S)) ∧ S ⊆ closure (interior S) := by
  obtain ⟨h1, h2⟩ := small_of_convex hK hne hO
  subst hS
  rw [← k.preimage_interior]
  constructor
  · intro x hx N hN
    obtain ⟨B, a1, a2, a3, a4⟩ := h1 (k x) hx (k '' N) (k.isOpenMap.image_mem_nhds hN)
    refine ⟨k ⁻¹' B, a1.preimage k.continuous, a2, fun y hy => ?_, ?_⟩
    · obtain ⟨z, hz, e⟩ := a3 hy
      rwa [← k.injective e]
    · rw [← preimage_inter]
      exact k.isPreconnected_preimage.2 a4
  · rw [← k.preimage_closure]
    exact preimage_mono h2

/-- The homeomorphism `(τ, z) ↦ (τ - r/2, z)`. -/
noncomputable def shear0 : E0 ≃ₜ ℝ × ℂ where
  toFun x := (x.1 - ‖x.2‖ / 2, x.2)
  invFun x := (x.1 + ‖x.2‖ / 2, x.2)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem isGoodRegion_spear (v : ℝ) {R : ℝ} (hR : 0 < R) : IsGoodRegion (E0Spear.spear v R) {x | E0.rad x ≤ R} v R := by
  have h1 : E0Spear.spear v R = shear0 ⁻¹' ((Ici v ×ˢ Metric.closedBall (0 : ℂ) R) ∩ univ) := by
    ext x
    rw [inter_univ]
    show _ ↔ _ ∧ _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Iff.rfl
  obtain ⟨h2, h3⟩ := small_of_homeo shear0 h1 ((convex_Ici v).prod (convex_closedBall _ _)) (interior_box_nonempty v hR) isOpen_univ
  exact ⟨hR, E0SpearCurves.isSpearRegion_spear hR, fun z a b _ => ⟨a, b⟩, fun _ _ _ => rfl, h2, h3⟩

theorem isGoodRegion_bspear (v : ℝ) {R : ℝ} (hR : 0 < R) :
    IsGoodRegion (E0BluntSpear.bspear v R) {x | 0 < E0.rad x ∧ E0.rad x ≤ R} v R := by
  have h1 : E0BluntSpear.bspear v R = shear0 ⁻¹' ((Ici v ×ˢ Metric.closedBall (0 : ℂ) R) ∩ {x | x.2 ≠ 0}) := by
    ext x
    show _ ↔ (_ ∧ _) ∧ _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, norm_pos_iff.1 h.2.1⟩, fun h => ⟨h.1.1, norm_pos_iff.2 h.2, h.1.2⟩⟩
  obtain ⟨h2, h3⟩ := small_of_homeo shear0 h1 ((convex_Ici v).prod (convex_closedBall _ _)) (interior_box_nonempty v hR)
    (isOpen_ne_fun continuous_snd continuous_const)
  exact ⟨hR, E0SpearCurves.isSpearRegion_bspear hR, fun z a b c => ⟨a, c, b⟩, fun z hz h0 => absurd h0 (ne_of_gt hz.2.1), h2, h3⟩

end Region

section Coord

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}

omit [SingularGXStructure 𝐆 𝐗 M] in
open Classical in
/-- **`φ` in the printed coordinates `(τ, r e^{iθ})`**, for `φ : U → T ⊆ 𝔼₀` (and a constant out of `U`). -/
noncomputable def coord {U : Set M} {T : Set Mod0} (φ : U ≃ₜ T) (q : M) : E0 := if h : q ∈ U then co (φ ⟨q, h⟩) else (0, 0)

omit [SingularGXStructure 𝐆 𝐗 M] in
theorem coord_of_mem {U : Set M} {T : Set Mod0} (φ : U ≃ₜ T) {q : M} (h : q ∈ U) : coord φ q = co (φ ⟨q, h⟩) := dif_pos h

/-- `F : U → S` and `Φ : S → U` are inverse to each other; on `Int(U)`, which is `F⁻¹(Int(S))`, `F` is a chart `e₀` of `M` into `𝔼₀`. -/
structure IsCoord (U : Set M) (S : Set E0) (F : M → E0) (Φ : E0 → M) : Prop where
  maps : MapsTo F U S
  cont : ContinuousOn F U
  inv_mem : MapsTo Φ S U
  inv_cont : ContinuousOn Φ S
  left_inv : ∀ q ∈ U, Φ (F q) = q
  right_inv : ∀ x ∈ S, F (Φ x) = x
  mem_interior : ∀ q ∈ U, (q ∈ interior U ↔ F q ∈ interior S)
  chart : ∃ e₀ : OpenPartialHomeomorph M (ℝ × ℂ), IsEChart none e₀ ∧ e₀.source = interior U ∧ e₀.target = interior S ∧
    (∀ q ∈ interior U, e₀ q = F q) ∧ ∀ x ∈ interior S, e₀.symm x = Φ x

/-- **The interior of `U` is `φ⁻¹` of that of `T`**, for every singular isomorphism `φ : U → T ⊆ 𝔼₀`. (From the first audit of
`GX/BTZ/EGeZeroSpears.lean`.) -/
theorem interior_eq_pull (hM : IsSpacetime C) {U : Set M} {T : Set Mod0} {φ : U ≃ₜ T} (h : IsSingIso φ) :
    interior U = pull φ (interior T) := by
  haveI := hM.t2
  haveI := (isSpacetime_model none).t2
  haveI := hM.isEManifold.locallyConnectedSpace
  apply Subset.antisymm
  · intro q hq
    have hf := h.isAEMorphism_restrict (O := ⟨interior U, isOpen_interior⟩) interior_subset
    have ho := EGeZeroExtensions.isOpenEmbedding_of_injOn_reg (EGeZeroExtensions.isEManifold_opens hM.isEManifold _)
      (isSpacetime_model none).isEManifold hf
      fun x _ y _ hxy => Subtype.ext (congrArg (fun z : U => (z : M)) (φ.injective (Subtype.ext hxy)))
    exact ⟨interior_subset hq, mem_interior.2 ⟨_, by rintro _ ⟨x, rfl⟩; exact (φ _).2, ho.isOpen_range, ⟨⟨q, hq⟩, rfl⟩⟩⟩
  · rintro q ⟨hq, hx⟩
    refine mem_interior.2 ⟨_, by rintro _ ⟨x, rfl⟩; exact (φ.symm _).2, (EGeZeroBluntSpear.inv_isOpenEmbedding hM h).isOpen_range, ⟨⟨_, hx⟩, ?_⟩⟩
    simp

/-- The coordinate of a singular isomorphism. -/
theorem exists_isCoord (hM : IsSpacetime C) {U : Set M} {S : Set E0} {φ : U ≃ₜ (co ⁻¹' S : Set Mod0)} (hφ : IsSingIso φ)
    (hne : (interior S).Nonempty) : ∃ Φ, IsCoord U S (coord φ) Φ := by
  haveI := hM.t2
  haveI := (isSpacetime_model none).t2
  haveI := hM.isEManifold.locallyConnectedSpace
  have hsy : ∀ x ∈ S, co.symm x ∈ (co ⁻¹' S : Set Mod0) := fun x hx => by
    show co (co.symm x) ∈ S
    rwa [co.apply_symm_apply]
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀S := interior_subset hx₀
  haveI : Nonempty M := ⟨φ.symm ⟨_, hsy _ hx₀S⟩⟩
  classical
  set Φ : E0 → M := fun x => if h : co.symm x ∈ (co ⁻¹' S : Set Mod0) then φ.symm ⟨_, h⟩ else Classical.arbitrary M with hΦ
  have hΦS : ∀ x (hx : x ∈ S), Φ x = φ.symm ⟨_, hsy x hx⟩ := fun x hx => dif_pos (hsy x hx)
  have hr : ∀ x ∈ S, coord φ (Φ x) = x := fun x hx => by
    rw [hΦS x hx, coord_of_mem φ (φ.symm _).2]; simp
  have hl : ∀ q ∈ U, Φ (coord φ q) = q := fun q hq => by
    have h1 : coord φ q ∈ S := by rw [coord_of_mem φ hq]; exact (φ ⟨q, hq⟩).2
    rw [hΦS _ h1]
    have h2 : (⟨co.symm (coord φ q), hsy _ h1⟩ : (co ⁻¹' S : Set Mod0)) = φ ⟨q, hq⟩ := Subtype.ext (by
      show co.symm (coord φ q) = _
      rw [coord_of_mem φ hq, co.symm_apply_apply])
    rw [h2, φ.symm_apply_apply]
  have hint : ∀ q ∈ U, (q ∈ interior U ↔ coord φ q ∈ interior S) := fun q hq => by
    rw [interior_eq_pull hM hφ, coord_of_mem φ hq]
    have h1 : interior (co ⁻¹' S : Set Mod0) = co ⁻¹' interior S := (co.preimage_interior S).symm
    rw [h1]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hq, h⟩⟩
  have hΦU : MapsTo Φ S U := fun x hx => by rw [hΦS x hx]; exact (φ.symm _).2
  refine ⟨Φ, fun q hq => ?_, ?_, hΦU, ?_, hl, hr, hint, ?_⟩
  · rw [coord_of_mem φ hq]; exact (φ ⟨q, hq⟩).2
  · rw [continuousOn_iff_continuous_restrict]
    have h1 : U.restrict (coord φ) = fun q => co (φ q) := funext fun q => coord_of_mem φ q.2
    rw [h1]
    exact co.continuous.comp (continuous_subtype_val.comp φ.continuous)
  · rw [continuousOn_iff_continuous_restrict]
    have h1 : S.restrict Φ = fun x => (φ.symm ⟨_, hsy x.1 x.2⟩ : M) := funext fun x => hΦS x.1 x.2
    rw [h1]
    exact continuous_subtype_val.comp (φ.symm.continuous.comp ((co.symm.continuous.comp continuous_subtype_val).subtype_mk _))
  · have hf := hφ.isAEMorphism_restrict (O := ⟨interior U, isOpen_interior⟩) interior_subset
    have ho := EGeZeroExtensions.isOpenEmbedding_of_injOn_reg (EGeZeroExtensions.isEManifold_opens hM.isEManifold _)
      (isSpacetime_model none).isEManifold hf
      fun x _ y _ hxy => Subtype.ext (congrArg (fun z : U => (z : M)) (φ.injective (Subtype.ext hxy)))
    have hx₁ : Φ x₀ ∈ interior U := (hint _ (hΦU hx₀S)).2 (by rw [hr _ hx₀S]; exact hx₀)
    obtain ⟨e₀, he₀, hs, h2⟩ := exists_isEChart (a := none) ho hf (x := Φ x₀) hx₁
    have h3 : ∀ q ∈ interior U, e₀ q = coord φ q := fun q hq => by
      rw [coord_of_mem φ (interior_subset hq)]; exact h2 ⟨q, hq⟩
    have hs' : e₀.source = interior U := hs
    have h4 : ∀ x ∈ interior S, Φ x ∈ e₀.source ∧ e₀ (Φ x) = x := fun x hx => by
      have hxS := interior_subset hx
      have h5 : Φ x ∈ interior U := (hint _ (hΦU hxS)).2 (by rw [hr _ hxS]; exact hx)
      exact ⟨hs' ▸ h5, by rw [h3 _ h5, hr _ hxS]⟩
    refine ⟨e₀, he₀, hs', ?_, h3, fun x hx => ?_⟩
    · ext x
      constructor
      · intro hx
        have h5 := e₀.map_target hx
        rw [hs'] at h5
        rw [← e₀.right_inv hx, h3 _ h5]
        exact (hint _ (interior_subset h5)).1 h5
      · intro hx
        rw [← (h4 x hx).2]; exact e₀.map_source (h4 x hx).1
    · obtain ⟨h5, h6⟩ := h4 x hx
      conv_lhs => rw [← h6]
      exact e₀.left_inv h5

end Coord

/-! ## 3. The coordinate is, near a regular point of `M` and near the vertex, the restriction of a chart of `M` -/

section Extend

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}

/-- Two maps that differ near each point of a connected open set by an isometry of `𝕄` differ by one isometry. -/
theorem exists_smul_of_locally {O : Set E0} (hOc : IsPreconnected O) (hne : O.Nonempty) {u w : E0 → 𝐗}
    (hu : ∀ z ∈ O, map u (𝓝 z) = 𝓝 (u z)) (h : ∀ z ∈ O, ∃ g : 𝐆, ∀ᶠ z' in 𝓝 z, w z' = g • u z') : ∃ g : 𝐆, ∀ z ∈ O, w z = g • u z := by
  choose! g hg using h
  have huniq : ∀ z ∈ O, ∀ g₁ g₂ : 𝐆, (∀ᶠ z' in 𝓝 z, w z' = g₁ • u z') → (∀ᶠ z' in 𝓝 z, w z' = g₂ • u z') → g₁ = g₂ := by
    intro z hz g₁ g₂ h1 h2
    have h3 : ∀ᶠ p in 𝓝 (u z), g₁ • p = g₂ • p := by
      rw [← hu z hz, eventually_map]
      filter_upwards [h1, h2] with z' a b
      rw [← a, ← b]
    obtain ⟨A, hA, hAo, hzA⟩ := mem_nhds_iff.1 h3
    exact Causal.eq_of_eqOn hAo ⟨_, hzA⟩ hA
  haveI : PreconnectedSpace O := Subtype.preconnectedSpace hOc
  have hl : IsLocallyConstant (fun z : O => g z) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    have h1 := (hg z z.2).eventually_nhds
    rw [nhds_subtype_eq_comap]
    have h2 : ∀ᶠ z' in 𝓝 (z : E0), ∀ hz' : z' ∈ O, g z' = g z := by
      filter_upwards [h1] with z' h3 hz'
      exact huniq z' hz' _ _ (hg z' hz') h3
    exact (h2.comap Subtype.val).mono fun z' h3 => h3 z'.2
  obtain ⟨z₀, hz₀⟩ := hne
  refine ⟨g z₀, fun z hz => ?_⟩
  rw [← hl.apply_eq_of_preconnectedSpace ⟨z, hz⟩ ⟨z₀, hz₀⟩]
  exact (hg z hz).self_of_nhds

/-- A flat chart of `M`, an isometry of `𝕄`, and the inverse of a flat chart of `𝔼₀` make a chart of `M` into `𝔼₀`. -/
theorem exists_isEChart_smul {c : OpenPartialHomeomorph M 𝐗} (hc : c ∈ aeAtlas 𝐆 𝐗 M) {d : OpenPartialHomeomorph Mod0 𝐗}
    (hd : d ∈ aeAtlas 𝐆 𝐗 Mod0) (g : 𝐆) {x : M} (hx : x ∈ c.source) (hxd : g • c x ∈ d.target) :
    ∃ e : OpenPartialHomeomorph M (ℝ × ℂ), IsEChart none e ∧ x ∈ e.source ∧
      ∀ q ∈ c.source, ∀ y ∈ d.source, d y = g • c q → q ∈ e.source ∧ e q = co y := by
  set e₁ : OpenPartialHomeomorph M Mod0 := (c.transHomeomorph (Homeomorph.smul g)).trans d.symm with he₁
  have hes : ∀ y, y ∈ e₁.source ↔ y ∈ c.source ∧ g • c y ∈ d.target := fun y => Iff.rfl
  have hey : ∀ y, e₁ y = d.symm (g • c y) := fun y => rfl
  set O : Opens M := ⟨e₁.source, e₁.open_source⟩ with hO
  set f : O → Mod0 := fun y => e₁ y with hf
  have hfo : IsOpenEmbedding f := e₁.open_target.isOpenEmbedding_subtypeVal.comp e₁.toHomeomorphSourceTarget.isOpenEmbedding
  have hreg : ∀ y : O, y ∈ Reg 𝐆 𝐗 O := fun y => by
    rw [reg_opensSingular]; exact mem_support.2 ⟨c, hc, ((hes _).1 y.2).1⟩
  haveI : LocallyConnectedSpace Mod0 := (isSpacetime_model none).isEManifold.locallyConnectedSpace
  haveI : LocallyConnectedSpace O := hfo.locallyConnectedSpace
  have hfm : IsAEMorphism 𝐆 𝐗 f := by
    refine isAEMorphismOf_of_charts (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 O).1 (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 Mod0).1 hfo.continuous
      (isPortly_reg 𝐆 𝐗 O) fun y _ => ?_
    obtain ⟨c₁, hc₁, c₂, hc₂, h1, h2, k, hk⟩ := exists_charts (isAEMorphism_opensSingular_val O) O.isOpen.isOpenEmbedding_subtypeVal (hreg y)
    obtain ⟨m, hm⟩ := eventually_chart_eq hc₂ hc h2 ((hes _).1 y.2).1
    have h3 : f y ∈ d.source := d.map_target ((hes _).1 y.2).2
    refine ⟨c₁, hc₁, d, hd, h1, h3, g * m * k, ?_⟩
    filter_upwards [hk, continuous_subtype_val.continuousAt.eventually hm] with z a1 a2
    show d (e₁ z) = _
    rw [hey, d.right_inv ((hes _).1 z.2).2, a2, a1, mul_smul, mul_smul]
  obtain ⟨e, he, hs, h2⟩ := exists_isEChart (a := none) hfo hfm (x := x) ((hes x).2 ⟨hx, hxd⟩)
  have hs' : e.source = e₁.source := hs
  refine ⟨e, he, hs' ▸ (hes x).2 ⟨hx, hxd⟩, fun q hq y hy hqy => ?_⟩
  have h3 : q ∈ e₁.source := (hes q).2 ⟨hq, hqy ▸ d.map_source hy⟩
  refine ⟨hs' ▸ h3, (h2 ⟨q, h3⟩).trans ?_⟩
  show co (e₁ q) = co y
  rw [hey, ← hqy, d.left_inv hy]

variable {U : Set M} {S D : Set E0} {v R : ℝ} {F : M → E0} {Φ : E0 → M}

/-- `F` extends at `x`: near `x`, on `U`, it is the restriction of a chart of `M` into `𝔼₀`. -/
def ExtendsAt (U : Set M) (F : M → E0) (x : M) : Prop :=
  ∃ e : OpenPartialHomeomorph M (ℝ × ℂ), IsEChart none e ∧ x ∈ e.source ∧ ∀ᶠ q in 𝓝[U] x, q ∈ e.source ∧ e q = F q

/-- In the interior. -/
theorem IsCoord.extendsAt_interior (hF : IsCoord U S F Φ) {x : M} (hx : x ∈ interior U) : ExtendsAt U F x := by
  obtain ⟨e₀, he₀, hs, -, h1, -⟩ := hF.chart
  refine ⟨e₀, he₀, hs ▸ hx, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (isOpen_interior.mem_nhds hx)] with q hq using ⟨hs ▸ hq, h1 q hq⟩

/-- **At a regular point of `M` that is off the axis**, on the boundary too. -/
theorem IsCoord.extendsAt_reg (hS : IsGoodRegion S D v R) (hF : IsCoord U S F Φ) {x : M} (hxU : x ∈ U) (hx : x ∈ Reg 𝐆 𝐗 M)
    (h0 : 0 < E0.rad (F x)) : ExtendsAt U F x := by
  obtain ⟨e₀, he₀, -, ht, -, h1⟩ := hF.chart
  obtain ⟨c, hc, hxc⟩ := mem_support.1 hx
  have hFx : co.symm (F x) ∈ Reg 𝐆 𝐗 Mod0 := mem_reg_iff0.2 (by rw [co.apply_symm_apply]; exact norm_pos_iff.1 h0)
  obtain ⟨d, hd, hxd⟩ := mem_support.1 hFx
  have hΦx : Φ (F x) = x := hF.left_inv x hxU
  have hxS := hF.maps hxU
  obtain ⟨N, hN, hNc⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hF.inv_cont _ hxS (c.open_source.mem_nhds (by rw [hΦx]; exact hxc)))
  obtain ⟨B, hB, hxB, hBN, hBc⟩ := hS.small _ hxS (N ∩ (co.symm ⁻¹' d.source ∩ {z | 0 < E0.rad z}))
    (inter_mem hN (inter_mem (co.symm.continuous.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds hxd))
      ((isOpen_lt continuous_const E0.continuous_rad).mem_nhds h0)))
  have hBΦ : ∀ z ∈ B ∩ S, Φ z ∈ c.source := fun z hz => hNc ⟨(hBN hz.1).1, hz.2⟩
  have hcl : B ∩ S ⊆ closure (B ∩ interior S) := fun z hz => hB.inter_closure ⟨hz.1, hS.dense hz.2⟩
  have hOne : (B ∩ interior S).Nonempty := closure_nonempty_iff.1 ⟨_, hcl ⟨hxB, hxS⟩⟩
  have hloc : ∃ g : 𝐆, ∀ z ∈ B ∩ interior S, d (co.symm z) = g • c (Φ z) := by
    refine exists_smul_of_locally hBc hOne (u := fun z => c (Φ z)) (w := fun z => d (co.symm z)) (fun z hz => ?_) fun z hz => ?_
    · have hz' : z ∈ e₀.target := ht ▸ hz.2
      have h2 : (fun z => c (Φ z)) =ᶠ[𝓝 z] fun z => c (e₀.symm z) := by
        filter_upwards [isOpen_interior.mem_nhds hz.2] with y hy
        rw [h1 y hy]
      rw [Filter.map_congr h2, show (fun z => c (e₀.symm z)) = c ∘ e₀.symm from rfl, ← Filter.map_map, e₀.symm.map_nhds_eq hz',
        c.map_nhds_eq (by rw [h1 z hz.2]; exact hBΦ z ⟨hz.1, interior_subset hz.2⟩), h1 z hz.2]
    · have hz' : z ∈ e₀.target := ht ▸ hz.2
      obtain ⟨c₁, hc₁, d₁, hd₁, a1, a2, k, hk⟩ := EGeZeroAddParam.exists_flat_charts he₀ hz' (norm_pos_iff.1 (hBN hz.1).2.2)
      obtain ⟨m, hm⟩ := eventually_chart_eq hc₁ hc a1 (by rw [h1 z hz.2]; exact hBΦ z ⟨hz.1, interior_subset hz.2⟩)
      obtain ⟨n, hn⟩ := eventually_chart_eq hd₁ hd a2 (hBN hz.1).2.1
      refine ⟨n * k⁻¹ * m⁻¹, ?_⟩
      filter_upwards [hk, (e₀.continuousAt_symm hz').eventually hm, co.symm.continuous.continuousAt.eventually hn,
        isOpen_interior.mem_nhds hz.2] with y b1 b2 b3 b4
      rw [h1 y b4] at b1 b2
      rw [b3, b2, b1, mul_smul, mul_smul, inv_smul_smul, inv_smul_smul]
  obtain ⟨g, hg⟩ := hloc
  -- on the boundary, by continuity
  have hall : ∀ z ∈ B ∩ S, d (co.symm z) = g • c (Φ z) := by
    intro z hz
    haveI : (𝓝[B ∩ interior S] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl hz)
    have h2 : Tendsto (fun y => d (co.symm y)) (𝓝[B ∩ interior S] z) (𝓝 (d (co.symm z))) :=
      ((d.continuousAt (hBN hz.1).2.1).tendsto.comp co.symm.continuous.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun y => g • c (Φ y)) (𝓝[B ∩ interior S] z) (𝓝 (g • c (Φ z))) :=
      (((c.continuousAt (hBΦ z hz)).tendsto.comp ((hF.inv_cont z hz.2).tendsto.mono_left
        (nhdsWithin_mono z fun y hy => interior_subset hy.2)))).const_smul g
    exact tendsto_nhds_unique (h2.congr' (eventually_nhdsWithin_of_forall hg)) h3
  have hx2 := hall _ ⟨hxB, hxS⟩
  rw [hΦx] at hx2
  obtain ⟨e, he, hxe, h4⟩ := exists_isEChart_smul hc hd g hxc (hx2 ▸ d.map_source hxd)
  refine ⟨e, he, hxe, ?_⟩
  filter_upwards [hF.cont x hxU (hB.mem_nhds hxB), self_mem_nhdsWithin] with q hq hqU
  have h5 := hall _ ⟨hq, hF.maps hqU⟩
  rw [hF.left_inv q hqU] at h5
  have h6 := h4 q (by rw [← hF.left_inv q hqU]; exact hBΦ _ ⟨hq, hF.maps hqU⟩) _ (hBN hq).2.1 h5
  rwa [co.apply_symm_apply] at h6

/-- A point of `U` on the axis is a BTZ point of `M`, the vertex included. -/
theorem IsCoord.mem_singType_zero (hM : IsSpacetime C) (hS : IsGoodRegion S D v R) (hF : IsCoord U S F Φ) {x : M} (hxU : x ∈ U)
    (h0 : E0.rad (F x) = 0) : x ∈ singType M 0 ∧ ∀ᶠ t in 𝓝[>] (F x).1, ((t, 0) : E0) ∈ interior S ∧ Φ (t, 0) ∈ singType M 0 := by
  obtain ⟨e₀, he₀, hs, ht, -, h1⟩ := hF.chart
  have hxS := hF.maps hxU
  have hSe := hS.axis _ hxS h0
  have hFx : F x = ((F x).1, 0) := Prod.ext rfl (norm_eq_zero.1 h0)
  have hv : v ≤ (F x).1 := by
    have h2 := ((hS.region.mem_iff _).1 hxS).1
    rw [E0.fcoord, h0] at h2; linarith
  have h2 : ∀ t ∈ Ioi (F x).1, ((t, 0) : E0) ∈ interior S ∧ Φ (t, 0) ∈ singType M 0 := fun t ht' => by
    have h3 : ((t, 0) : E0) ∈ interior S := by
      rw [hSe, E0Spear.interior_spear hS.pos]
      have h4 : (F x).1 < t := ht'
      exact ⟨by simp [E0.fcoord, E0.rad]; linarith, by simp [E0.rad, hS.pos]⟩
    have h4 : ((t, 0) : E0) ∈ e₀.target := ht ▸ h3
    refine ⟨h3, ?_⟩
    rw [← h1 _ h3]
    exact ⟨(he₀.mem_sing_iff none_ne_twoPi (e₀.map_target h4)).2 (by rw [e₀.right_inv h4]), hasType_of_isEChart he₀ (e₀.map_target h4)⟩
  refine ⟨?_, eventually_nhdsWithin_of_forall h2⟩
  have h3 : Tendsto (fun t : ℝ => Φ (t, 0)) (𝓝[>] (F x).1) (𝓝 x) := by
    have h4 : Tendsto (fun t : ℝ => ((t, 0) : E0)) (𝓝[>] (F x).1) (𝓝[S] F x) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun t ht' => interior_subset (h2 t ht').1⟩
      have h5 : Continuous fun t : ℝ => ((t, 0) : E0) := by fun_prop
      have h6 := h5.tendsto (F x).1
      rw [← hFx] at h6
      exact h6.mono_left nhdsWithin_le_nhds
    have h5 := (hF.inv_cont _ hxS).tendsto.comp h4
    rwa [hF.left_inv x hxU] at h5
  exact (isClosed_singType hM.isEManifold 0).mem_of_tendsto h3 (eventually_nhdsWithin_of_forall fun t ht' => (h2 t ht').2)

/-- **At a point of the axis**, the vertex included: `btzprop:isom` (l.378) for the change of charts. -/
theorem IsCoord.extendsAt_axis (hM : IsSpacetime C) (hS : IsGoodRegion S D v R) (hF : IsCoord U S F Φ) {x : M} (hxU : x ∈ U)
    (h0 : E0.rad (F x) = 0) : ExtendsAt U F x := by
  haveI := hM.isEManifold.locallyConnectedSpace
  haveI : LocallyConnectedSpace Mod0 := (isSpacetime_model none).isEManifold.locallyConnectedSpace
  obtain ⟨hx0, hev⟩ := hF.mem_singType_zero hM hS hxU h0
  obtain ⟨e₀, he₀, hs, ht, h2, h1⟩ := hF.chart
  obtain ⟨e, ⟨b, he⟩, hxe⟩ := IsEGeZeroManifold.exists_chart hM.isEManifold x
  have hb : b = none := by
    have h5 := (hasType_of_isEChart he hxe).unique hx0.1 hx0.2
    rcases b with _ | θ
    · rfl
    · exact absurd h5 (ne_of_gt θ.2)
  subst hb
  have hΦx : Φ (F x) = x := hF.left_inv x hxU
  have hxS := hF.maps hxU
  obtain ⟨N, hN, hNc⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hF.inv_cont _ hxS (e.open_source.mem_nhds (by rw [hΦx]; exact hxe)))
  obtain ⟨B, hB, hxB, hBN, hBc⟩ := hS.small _ hxS N hN
  have hBΦ : ∀ z ∈ B ∩ S, Φ z ∈ e.source := fun z hz => hNc ⟨hBN hz.1, hz.2⟩
  have hO : IsOpen (B ∩ interior S) := hB.inter isOpen_interior
  have hcl : B ∩ S ⊆ closure (B ∩ interior S) := fun z hz => hB.inter_closure ⟨hz.1, hS.dense hz.2⟩
  have hOt : B ∩ interior S ⊆ e₀.target := fun z hz => ht ▸ hz.2
  have hOe : ∀ z ∈ B ∩ interior S, Φ z ∈ e.source := fun z hz => hBΦ z ⟨hz.1, interior_subset hz.2⟩
  -- the image of `B ∩ Int(S)` by the change of charts
  have hWo : IsOpen (e₀.symm '' (B ∩ interior S)) := e₀.symm.isOpen_image_of_subset_source hO hOt
  have hWe : e₀.symm '' (B ∩ interior S) ⊆ e.source := by rintro _ ⟨z, hz, rfl⟩; rw [h1 z hz.2]; exact hOe z hz
  have hAo : IsOpen (e '' (e₀.symm '' (B ∩ interior S))) := e.isOpen_image_of_subset_source hWo hWe
  set P : Opens Mod0 := ⟨co ⁻¹' (e '' (e₀.symm '' (B ∩ interior S))), hAo.preimage co.continuous⟩ with hP
  have hPd : P ≤ EGeZeroAddParam.dom e := by
    rintro w ⟨_, ⟨z, hz, rfl⟩, hw⟩
    show co w ∈ e.target
    rw [← hw]; exact e.map_source (hWe ⟨z, hz, rfl⟩)
  have hPi : ∀ w : P, e.symm (co w) ∈ e₀.source := by
    rintro ⟨w, _, ⟨z, hz, rfl⟩, hw⟩
    show e.symm (co w) ∈ _
    rw [← hw, e.left_inv (hWe ⟨z, hz, rfl⟩)]; exact e₀.map_target (hOt hz)
  set Q : Opens M := ⟨e₀.source, e₀.open_source⟩ with hQ
  set i : P → Q := fun w => ⟨e.symm (co w), hPi w⟩ with hi
  haveI : LocallyConnectedSpace P := P.isOpen.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  haveI : LocallyConnectedSpace Q := Q.isOpen.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  haveI : LocallyConnectedSpace (EGeZeroAddParam.dom e) := (EGeZeroAddParam.dom e).isOpen.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  have him : IsAEMorphism 𝐆 𝐗 i := isAEMorphism_of_val_comp Q
    ((EGeZeroAddParam.isAEMorphism_inv he).comp (isAEMorphism_opensInclusion hPd))
  have hio : IsOpenEmbedding i := IsOpenEmbedding.of_comp _ Q.isOpen.isOpenEmbedding_subtypeVal
    ((EGeZeroAddParam.isOpenEmbedding_inv e).comp (EGeZeroExtensions.isOpenEmbedding_opensInclusion hPd))
  set f : Q → Mod0 := fun y => co.symm (e₀ y) with hf
  have hfm : IsAEMorphism 𝐆 𝐗 f := he₀
  have hfo : IsOpenEmbedding f := co.symm.isOpenEmbedding.comp (e₀.open_target.isOpenEmbedding_subtypeVal.comp e₀.toHomeomorphSourceTarget.isOpenEmbedding)
  have hPc : IsPreconnected (P : Set Mod0) := by
    have h3 : co ⁻¹' (e '' (e₀.symm '' (B ∩ interior S))) = co.symm '' (e '' (e₀.symm '' (B ∩ interior S))) := (congrFun co.image_symm _).symm
    show IsPreconnected (co ⁻¹' (e '' (e₀.symm '' (B ∩ interior S))))
    rw [h3]
    exact ((hBc.image _ (e₀.continuousOn_symm.mono hOt)).image _ (e.continuousOn.mono hWe)).image _ co.symm.continuous.continuousOn
  obtain ⟨t, ⟨hti, htS⟩, htB⟩ : ∃ t : ℝ, (((t, 0) : E0) ∈ interior S ∧ Φ (t, 0) ∈ singType M 0) ∧ ((t, 0) : E0) ∈ B := by
    have h5 : Continuous fun t : ℝ => ((t, 0) : E0) := by fun_prop
    have hFx : F x = ((F x).1, 0) := Prod.ext rfl (norm_eq_zero.1 h0)
    have h6 : ∀ᶠ t in 𝓝[>] (F x).1, ((t, 0) : E0) ∈ B :=
      nhdsWithin_le_nhds (h5.continuousAt.preimage_mem_nhds (hB.mem_nhds (by rw [← hFx]; exact hxB)))
    exact (hev.and h6).exists
  have htO : ((t, 0) : E0) ∈ B ∩ interior S := ⟨htB, hti⟩
  have hwP : co.symm (e (Φ (t, 0))) ∈ P := by
    show co (co.symm (e (Φ (t, 0)))) ∈ e '' (e₀.symm '' (B ∩ interior S))
    rw [co.apply_symm_apply, ← h1 _ hti]; exact ⟨_, ⟨_, htO, rfl⟩, rfl⟩
  set ψ : P → Mod0 := fun w => co.symm (e₀ (e.symm (co w))) with hψdef
  have hψm : IsAEMorphism 𝐆 𝐗 ψ := IsAEMorphismOf.comp (f' := f) (f := i) hfm him
  have hψo : IsOpenEmbedding ψ := hfo.comp hio
  obtain ⟨τ₀, θ₀, hψ⟩ := BTZIsom.btzprop_isom_e0 P ⟨⟨_, hwP⟩, hPc⟩
    ⟨_, hwP, mem_sing_iff0.2 (by rw [co.apply_symm_apply]; exact (he.mem_sing_iff none_ne_twoPi (hOe _ htO)).1 htS.1)⟩ ψ
    hψm hψo.isLocalHomeomorph
  have hkey : ∀ z ∈ B ∩ interior S, BTZIsom.paperIsom τ₀ θ₀ (e (Φ z)) = z := by
    intro z hz
    have h3 : co.symm (e (Φ z)) ∈ P := by
      show co (co.symm (e (Φ z))) ∈ e '' (e₀.symm '' (B ∩ interior S))
      rw [co.apply_symm_apply, ← h1 _ hz.2]; exact ⟨_, ⟨_, hz, rfl⟩, rfl⟩
    have h4 := congrArg co (hψ ⟨_, h3⟩)
    have h5 : co (BTZIsom.isomE0 τ₀ θ₀ (co.symm (e (Φ z)))) = BTZIsom.paperIsom τ₀ θ₀ (co (co.symm (e (Φ z)))) := BTZIsom.toPaper_isomE0 _ _ _
    rw [co.apply_symm_apply] at h5
    refine h5.symm.trans (h4.symm.trans ?_)
    show co (co.symm (e₀ (e.symm (co (co.symm (e (Φ z))))))) = z
    rw [co.apply_symm_apply, co.apply_symm_apply, e.left_inv (hOe z hz), ← h1 z hz.2, e₀.right_inv (hOt hz)]
  have hall : ∀ z ∈ B ∩ S, BTZIsom.paperIsom τ₀ θ₀ (e (Φ z)) = z := by
    intro z hz
    haveI : (𝓝[B ∩ interior S] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl hz)
    have h3 : Tendsto (fun y => BTZIsom.paperIsom τ₀ θ₀ (e (Φ y))) (𝓝[B ∩ interior S] z) (𝓝 (BTZIsom.paperIsom τ₀ θ₀ (e (Φ z)))) :=
      ((BTZIsom.paperIsom τ₀ θ₀).continuous.tendsto _).comp ((e.continuousAt (hBΦ z hz)).tendsto.comp ((hF.inv_cont z hz.2).tendsto.mono_left
        (nhdsWithin_mono z fun y hy => interior_subset hy.2)))
    exact tendsto_nhds_unique (h3.congr' (eventually_nhdsWithin_of_forall hkey)) (tendsto_id.mono_left nhdsWithin_le_nhds)
  refine ⟨_, EGeZeroAddParam.isEChart_trans he τ₀ θ₀, by simpa using hxe, ?_⟩
  filter_upwards [hF.cont x hxU (hB.mem_nhds hxB), self_mem_nhdsWithin] with q hq hqU
  have h3 := hall _ ⟨hq, hF.maps hqU⟩
  have h4 := hBΦ _ ⟨hq, hF.maps hqU⟩
  rw [hF.left_inv q hqU] at h3 h4
  exact ⟨by simpa using h4, by simpa using h3⟩

end Extend

/-! ## 4. No singular point of `M` off the axis, out of the rim of the head -/

section Regular

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}
  {U : Set M} {S D : Set E0} {v R : ℝ} {F : M → E0} {Φ : E0 → M}

theorem IsCoord.mem_closure_interior (hS : IsGoodRegion S D v R) (hF : IsCoord U S F Φ) {x : M} (hxU : x ∈ U) : x ∈ closure (interior U) := by
  have hxS := hF.maps hxU
  haveI : (𝓝[interior S] F x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hS.dense hxS)
  have h1 : Tendsto Φ (𝓝[interior S] F x) (𝓝 x) := by
    have := (hF.inv_cont _ hxS).tendsto.mono_left (nhdsWithin_mono (F x) interior_subset)
    rwa [hF.left_inv x hxU] at this
  refine mem_closure_of_tendsto h1 (eventually_nhdsWithin_of_forall fun z hz => ?_)
  have hzS := interior_subset hz
  exact (hF.mem_interior _ (hF.inv_mem hzS)).2 (by rw [hF.right_inv z hzS]; exact hz)

/-- Along a causal curve that stays in the interior of `U`, `F` is causal in `𝔼₀`. -/
theorem IsCoord.le_interior (hM : IsSpacetime C) (hF : IsCoord U S F Φ) {c : ℝ → M} {W : Opens M} {a b : ℝ} (hab : a ≤ b)
    (hc : C.CausalCurveOn W c a b) (hin : ∀ t ∈ Icc a b, c t ∈ interior U) : E0.Le (F (c a)) (F (c b)) := by
  obtain ⟨e₀, he₀, hs, -, h2, -⟩ := hF.chart
  obtain ⟨V, -, hV⟩ := le_iff_of_chart hM he₀ (U := ⟨interior U, isOpen_interior⟩) hs.ge
  have h1 : C.CausalCurveOn ⟨interior U, isOpen_interior⟩ c a b :=
    Causal.CurveOn.restrict (hc.mono_opens C.isRelFamily_le le_top) le_rfl le_rfl le_top hin
  have h3 := (hV _ (hin a (left_mem_Icc.2 hab)) _ (hin b (right_mem_Icc.2 hab))).1 (h1.le_of_le le_rfl hab le_rfl)
  rw [h2 _ (hin a (left_mem_Icc.2 hab)), h2 _ (hin b (right_mem_Icc.2 hab))] at h3
  exact E0.le_of_le h3

/-- A path that ends in the interior of `U` is in it, if as long as it is, backwards, its coordinate is in a set `Z` whose trace on `S` is
compact and interior to `S`. -/
theorem IsCoord.path_mem_interior [T2Space M] (hF : IsCoord U S F Φ) {c : ℝ → M} (hc : ContinuousOn c (Icc 0 1)) (h1 : c 1 ∈ interior U) {Z : Set E0}
    (hZ : IsCompact (S ∩ Z)) (hZi : S ∩ Z ⊆ interior S)
    (hstep : ∀ t ∈ Icc (0 : ℝ) 1, (∀ s ∈ Icc t 1, c s ∈ interior U) → F (c t) ∈ Z) : c 0 ∈ interior U := by
  by_contra h0
  have hK : IsCompact (Icc (0 : ℝ) 1 ∩ c ⁻¹' (interior U)ᶜ) := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isOpen_interior.isClosed_compl) inter_subset_left
  obtain ⟨m, ⟨hm, hmU⟩, hmax⟩ := hK.exists_isGreatest ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩
  have hm1 : m < 1 := lt_of_le_of_ne hm.2 fun h => hmU (h ▸ h1)
  have hin : ∀ s ∈ Ioc m 1, c s ∈ interior U := fun s hs => by
    by_contra h
    exact absurd (hmax ⟨⟨hm.1.trans hs.1.le, hs.2⟩, h⟩) (not_le.2 hs.1)
  have hmem : ∀ s ∈ Ioc m 1, c s ∈ Φ '' (S ∩ Z) := fun s hs => by
    have h2 := interior_subset (hin s hs)
    exact ⟨F (c s), ⟨hF.maps h2, hstep s ⟨hm.1.trans hs.1.le, hs.2⟩ fun s' hs' => hin s' ⟨hs.1.trans_le hs'.1, hs'.2⟩⟩, hF.left_inv _ h2⟩
  have hcl : IsClosed (Φ '' (S ∩ Z)) := (hZ.image_of_continuousOn (hF.inv_cont.mono inter_subset_left)).isClosed
  haveI : (𝓝[Ioc m 1] m).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT hm1]; infer_instance
  have h2 : Tendsto c (𝓝[Ioc m 1] m) (𝓝 (c m)) := (hc m hm).mono_left (nhdsWithin_mono m fun s hs => ⟨hm.1.trans hs.1.le, hs.2⟩)
  obtain ⟨z, hz, hzm⟩ := hcl.mem_of_tendsto h2 (eventually_nhdsWithin_of_forall hmem)
  refine hmU ?_
  rw [← hzm]
  exact (hF.mem_interior _ (hF.inv_mem hz.1)).2 (by rw [hF.right_inv z hz.1]; exact hZi hz)

/-- **There is no massive point off the axis, out of the rim of the head.** Near such a point `x` the past, resp. the future, of `x` is in the
interior of `U`, on the side of the shaft, resp. of the head; and a massive line goes through `x`. -/
theorem IsCoord.notMem_singType_pos (hM : IsSpacetime C) (hS : IsGoodRegion S D v R) (hF : IsCoord U S F Φ) {x : M} (hxU : x ∈ U)
    (h0 : 0 < E0.rad (F x)) (hr : v < E0.fcoord (F x) ∨ E0.rad (F x) < R) {α : ℝ} (hα : 0 < α) : x ∉ singType M α := by
  intro hx
  haveI := hM.t2
  have hSF := singularFlatAxioms hM
  obtain ⟨σ, hσ0, -, -, hσc, hσr⟩ := hSF.massive_line α hα x hx
  have hσs : ∀ t, σ t ∈ singType M α := fun t => connectedComponentIn_subset _ _ (hσr ▸ mem_range_self t)
  have hσcont : Continuous σ := Causal.continuous_of_curveOn C.isRelFamily_lt fun a b => hσc a b
  obtain ⟨e₀, he₀, hs, -, h2, -⟩ := hF.chart
  -- a small ball around `F x`
  obtain ⟨δ, hδ, hball, hball'⟩ : ∃ δ > 0, Metric.closedBall (F x) δ ⊆ {z | 0 < E0.rad z} ∧
      (Metric.closedBall (F x) δ ⊆ {z | v < E0.fcoord z} ∨ Metric.closedBall (F x) δ ⊆ {z | E0.rad z < R}) := by
    have o1 : IsOpen {z : E0 | 0 < E0.rad z} := isOpen_lt continuous_const E0.continuous_rad
    rcases hr with hr | hr
    · obtain ⟨δ, hδ, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((o1.inter (isOpen_lt continuous_const E0.continuous_fcoord)).mem_nhds (⟨h0, hr⟩ : F x ∈ {z | 0 < E0.rad z} ∩ {z | v < E0.fcoord z}))
      exact ⟨δ, hδ, fun z hz => (h hz).1, Or.inl fun z hz => (h hz).2⟩
    · obtain ⟨δ, hδ, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((o1.inter (isOpen_lt E0.continuous_rad continuous_const)).mem_nhds (⟨h0, hr⟩ : F x ∈ {z | 0 < E0.rad z} ∩ {z | E0.rad z < R}))
      exact ⟨δ, hδ, fun z hz => (h hz).1, Or.inr fun z hz => (h hz).2⟩
  have hcomp : ∀ Z : Set E0, IsClosed Z → IsCompact (S ∩ (Metric.closedBall (F x) δ ∩ Z)) := fun Z hZ => by
    have h3 : S ∩ (Metric.closedBall (F x) δ ∩ Z) = Metric.closedBall (F x) δ ∩ (({z | v ≤ E0.fcoord z} ∩ {z | E0.rad z ≤ R}) ∩ Z) := by
      ext z
      constructor
      · rintro ⟨a, b, c⟩
        have := (hS.region.mem_iff z).1 a
        exact ⟨b, ⟨this.1, hS.region.rad_le z this.2⟩, c⟩
      · rintro ⟨b, ⟨a1, a2⟩, c⟩
        exact ⟨hS.closed z a1 a2 (hball b), b, c⟩
    rw [h3]
    exact (isCompact_closedBall _ _).inter_right (((isClosed_le continuous_const E0.continuous_fcoord).inter
      (isClosed_le E0.continuous_rad continuous_const)).inter hZ)
  obtain ⟨N, hN, hNF⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hF.cont x hxU (Metric.closedBall_mem_nhds _ hδ))
  obtain ⟨N', hN'N, hN'o, hxN'⟩ := mem_nhds_iff.1 hN
  set W : Opens M := ⟨N', hN'o⟩ with hW
  have hWF : ∀ m ∈ U, m ∈ W → F m ∈ Metric.closedBall (F x) δ := fun m hm hmW => hNF ⟨hN'N hmW, hm⟩
  have hfin : ∀ y ∈ W, y ∈ singType M α → y ∉ interior U := fun y hyW hy hyi => by
    have h3 := (he₀.mem_sing_iff none_ne_twoPi (hs ▸ hyi)).1 hy.1
    rw [h2 y hyi] at h3
    have h4 : 0 < E0.rad (F y) := hball (hWF y (interior_subset hyi) hyW)
    exact norm_pos_iff.1 h4 h3
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 (hσcont.continuousAt.preimage_mem_nhds (hN'o.mem_nhds (by rw [hσ0]; exact hxN')) : σ ⁻¹' N' ∈ 𝓝 (0 : ℝ))
  have hσW : ∀ t ∈ Icc (-(ε / 2)) (ε / 2), σ t ∈ W := fun t ht => hεW (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  have hlt : ∀ a b, -(ε / 2) ≤ a → a < b → b ≤ ε / 2 → C.lt W (σ a) (σ b) := fun a b h3 h4 h5 =>
    Causal.CurveOn.rel_of_lt C.isRelFamily_lt
      (Causal.CurveOn.restrict (hσc a b) le_rfl le_rfl le_top fun t ht => hσW t ⟨h3.trans ht.1, ht.2.trans h5⟩) le_rfl h4 le_rfl
  have hcl := hF.mem_closure_interior hS hxU
  rcases hball' with hb | hb
  · -- the past of `x`
    set y := σ (-(ε / 2)) with hy
    have hyx : C.lt W y x := by have := hlt (-(ε / 2)) 0 le_rfl (by linarith) (by linarith); rwa [hσ0] at this
    obtain ⟨q, hq, hqU⟩ := mem_closure_iff.1 hcl _ (C.isOpen_Iplus (U := W) (A := {y})) (Causal.Precausality.mem_Iplus_singleton.2 hyx)
    have hyq := Causal.Precausality.mem_Iplus_singleton.1 hq
    obtain ⟨c, hc, hc0, hc1⟩ := (hSF.causallyArcConnected W le_top y q).1.1 (C.le_of_lt hyq)
    refine hfin y (C.lt_mem_left hyx) (hσs _) ?_
    rw [← hc0]
    refine hF.path_mem_interior (Causal.CurveOn.continuousOn C.isRelFamily_le hc) (hc1 ▸ hqU)
      (hcomp {z | E0.rad z ≤ E0.rad (F q)} (isClosed_le E0.continuous_rad continuous_const)) ?_ fun t ht hin => ?_
    · rintro z ⟨hzS, hzb, hzr⟩
      have hqr := ((hS.region.mem_interior _).1 ((hF.mem_interior q (interior_subset hqU)).1 hqU)).2.1
      exact (hS.region.mem_interior z).2 ⟨hb hzb, lt_of_le_of_lt hzr hqr, ((hS.region.mem_iff z).1 hzS).2⟩
    · have h3 := hin t ⟨le_rfl, ht.2⟩
      have h4 := hF.le_interior hM ht.2 (Causal.CurveOn.restrict hc ht.1 le_rfl le_rfl fun s hs => hc.mem s ⟨ht.1.trans hs.1, hs.2⟩) hin
      rw [hc1] at h4
      exact ⟨hWF _ (interior_subset h3) (hc.mem t ht), E0Surgery.rad_le_of_le h4⟩
  · -- the future of `x`
    set y := σ (ε / 2) with hy
    have hxy : C.lt W x y := by have := hlt 0 (ε / 2) (by linarith) (by linarith) le_rfl; rwa [hσ0] at this
    obtain ⟨q, hq, hqU⟩ := mem_closure_iff.1 hcl _ (C.isOpen_Iminus (U := W) (A := {y})) (Causal.Precausality.mem_Iminus_singleton.2 hxy)
    have hqy := Causal.Precausality.mem_Iminus_singleton.1 hq
    obtain ⟨c, hc, hc0, hc1⟩ := (hSF.causallyArcConnected W le_top q y).1.1 (C.le_of_lt hqy)
    refine hfin y (C.lt_mem_right hxy) (hσs _) ?_
    have h5 : ContinuousOn (fun t => c (1 - t)) (Icc 0 1) := (Causal.CurveOn.continuousOn C.isRelFamily_le hc).comp (by fun_prop)
      fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h6 := hF.path_mem_interior h5 (by simpa [hc0] using hqU)
      (hcomp {z | E0.fcoord (F q) ≤ E0.fcoord z} (isClosed_le continuous_const E0.continuous_fcoord)) ?_ fun t ht hin => ?_
    · simpa [hc1] using h6
    · rintro z ⟨hzS, hzb, hzr⟩
      have hqr := ((hS.region.mem_interior _).1 ((hF.mem_interior q (interior_subset hqU)).1 hqU)).1
      exact (hS.region.mem_interior z).2 ⟨lt_of_lt_of_le hqr hzr, hb hzb, ((hS.region.mem_iff z).1 hzS).2⟩
    · have h3 := hin t ⟨le_rfl, ht.2⟩
      have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have h4 := hF.le_interior hM ht'.1 (Causal.CurveOn.restrict hc le_rfl ht'.2 le_rfl fun s hs => hc.mem s ⟨hs.1, hs.2.trans ht'.2⟩) fun s hs => by
        have := hin (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
        simpa using this
      rw [hc0] at h4
      exact ⟨hWF _ (interior_subset h3) (hc.mem _ ht'), E0SpearCurves.fcoord_le_of_le h4⟩

/-- **There is no BTZ point off the axis**, the rim included, if `U` is a spear; if it is a blunt one, that is asked: if `F x = (·, s₀ u)`, the
null ray of `x` to the axis, `s ↦ (a + s/2, s u)`, would have a first BTZ point; the points before it, regular, would be in its past. -/
theorem IsCoord.notMem_singType_zero (hM : IsSpacetime C) (hS : IsGoodRegion S D v R) (hF : IsCoord U S F Φ)
    (h0S : S = E0Spear.spear v R ∨ Disjoint U (singType M 0)) {x : M} (hxU : x ∈ U) (h0 : 0 < E0.rad (F x)) : x ∉ singType M 0 := by
  intro hx
  rcases h0S with h0S | h0S
  swap
  · exact h0S.le_bot ⟨hxU, hx⟩
  have hSF := singularFlatAxioms hM
  have hRp := hS.pos
  set s₀ := E0.rad (F x) with hs₀
  set u : ℂ := (F x).2 / (s₀ : ℂ) with hu
  have hs₀' : (s₀ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le]; exact div_self h0.ne'
  obtain ⟨hv, hR⟩ : v ≤ E0.fcoord (F x) ∧ s₀ ≤ R := by have := hF.maps hxU; rw [h0S] at this; exact this
  set a := E0.fcoord (F x) with ha
  set ρ : ℝ → E0 := fun s => (a + s / 2, (s : ℂ) * u) with hρ
  have hρr : ∀ s, 0 ≤ s → E0.rad (ρ s) = s := fun s h => by
    simp only [hρ, E0.rad, norm_mul, hu1, mul_one, Complex.norm_real, Real.norm_of_nonneg h]
  have hρf : ∀ s, 0 ≤ s → E0.fcoord (ρ s) = a := fun s h => by rw [E0.fcoord, hρr s h]; simp [hρ]
  have hρc : Continuous ρ := by simp only [hρ]; fun_prop
  have hρx : ρ s₀ = F x := by
    refine Prod.ext ?_ ?_
    · show a + s₀ / 2 = _
      rw [ha, E0.fcoord]; ring
    · show (s₀ : ℂ) * ((F x).2 / s₀) = _
      field_simp
  have hρS : ∀ s ∈ Icc 0 s₀, ρ s ∈ S := fun s hs => by
    rw [h0S]; exact ⟨by rw [hρf s hs.1]; exact hv, by rw [hρr s hs.1]; exact hs.2.trans hR⟩
  have hρcurve : ∀ a' b', 0 ≤ a' → E0.causality.CausalCurveOn ⊤ ρ a' b' := fun a' b' h =>
    E0.causalCurveOn_of_curveOn (E0.curveOn_of_continuousOn (W := ⊤) hρc.continuousOn (fun _ _ => trivial) fun s hs s' _ hss =>
      E0BluntSpear.le_infall hu1 (h.trans hs.1) hss.le)
  set γ : ℝ → M := fun s => Φ (ρ s) with hγ
  have hγU : ∀ s ∈ Icc 0 s₀, γ s ∈ U := fun s hs => hF.inv_mem (hρS s hs)
  have hγF : ∀ s ∈ Icc 0 s₀, F (γ s) = ρ s := fun s hs => hF.right_inv _ (hρS s hs)
  have hγc : ContinuousOn γ (Icc 0 s₀) := hF.inv_cont.comp hρc.continuousOn hρS
  have hγx : γ s₀ = x := by show Φ (ρ s₀) = x; rw [hρx]; exact hF.left_inv x hxU
  -- near the axis the points are regular
  have h0I : (0 : ℝ) ∈ Icc 0 s₀ := ⟨le_rfl, h0.le⟩
  obtain ⟨e, he, -, hev⟩ := hF.extendsAt_axis hM hS (hγU 0 h0I) (by rw [hγF 0 h0I]; exact hρr 0 le_rfl)
  have hev' : ∀ᶠ s in 𝓝[Icc 0 s₀] 0, γ s ∈ e.source ∧ e (γ s) = F (γ s) :=
    (tendsto_nhdsWithin_iff.2 ⟨hγc 0 h0I, eventually_nhdsWithin_of_forall hγU⟩).eventually hev
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev'
  have hnear : ∀ s ∈ Icc 0 s₀, 0 < s → s < ε → γ s ∉ singType M 0 := fun s hs h1 h2 h3 => by
    obtain ⟨h4, h5⟩ := hball ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith, hs⟩
    have h6 := (he.mem_sing_iff none_ne_twoPi h4).1 h3.1
    rw [h5, hγF s hs] at h6
    have h7 := hρr s h1.le
    rw [E0.rad, h6, norm_zero] at h7
    linarith
  -- the first BTZ point
  set ε' := min (ε / 2) s₀ with hε'
  have hε'0 : 0 < ε' := lt_min (by linarith) h0
  have hsub : Icc ε' s₀ ⊆ Icc 0 s₀ := Icc_subset_Icc_left hε'0.le
  have hK : IsCompact (Icc ε' s₀ ∩ γ ⁻¹' singType M 0) := isCompact_Icc.of_isClosed_subset
    ((hγc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singType hM.isEManifold 0)) inter_subset_left
  obtain ⟨m, ⟨hm, hm0⟩, hmin⟩ := hK.exists_isLeast ⟨s₀, ⟨min_le_right _ _, le_rfl⟩, by show γ s₀ ∈ singType M 0; rw [hγx]; exact hx⟩
  have hmp : 0 < m := hε'0.trans_le hm.1
  have hbefore : ∀ s, 0 < s → s < m → γ s ∉ singType M 0 := fun s h1 h2 h3 => by
    have hs : s ∈ Icc 0 s₀ := ⟨h1.le, h2.le.trans hm.2⟩
    rcases lt_or_ge s ε' with h4 | h4
    · exact hnear s hs h1 (h4.trans_le ((min_le_left _ _).trans (by linarith))) h3
    · exact absurd (hmin ⟨⟨h4, hs.2⟩, h3⟩) (not_le.2 h2)
  have hreg : ∀ s, 0 < s → s < m → γ s ∈ Reg 𝐆 𝐗 M := fun s h1 h2 => by
    by_contra h3
    have hs : s ∈ Icc 0 s₀ := ⟨h1.le, h2.le.trans hm.2⟩
    obtain ⟨α, hα, h4⟩ := hM.isEManifold _ h3
    rcases (show 0 ≤ α from hα).lt_or_eq with h5 | rfl
    · refine hF.notMem_singType_pos hM hS (hγU s hs) ?_ (Or.inr ?_) h5 ⟨h3, h4⟩
      · rw [hγF s hs, hρr s h1.le]; exact h1
      · rw [hγF s hs, hρr s h1.le]; exact h2.trans_le (hm.2.trans hR)
    · exact hbefore s h1 h2 ⟨h3, h4⟩
  have hle : C.le ⊤ (γ (m / 2)) (γ m) := by
    have hsub' : ∀ s, m / 2 ≤ s → s ≤ m → s ∈ Icc 0 s₀ := fun s h1 h2 => ⟨by linarith, h2.trans hm.2⟩
    refine le_of_limit hM (by linarith) (fun t h1 h2 => ?_) ((hγc m ⟨hmp.le, hm.2⟩).mono fun s hs => hsub' s hs.1 hs.2.le)
    refine causalCurveOn_of_charts hM (hρcurve (m / 2) t (by linarith)) fun s hs => ?_
    have hs' := hsub' s hs.1 (hs.2.trans h2.le)
    have hsp : 0 < s := lt_of_lt_of_le (by linarith) hs.1
    obtain ⟨e', he', h3, h4⟩ := hF.extendsAt_reg hS (hγU s hs') (hreg s hsp (hs.2.trans_lt h2)) (by rw [hγF s hs', hρr s hsp.le]; exact hsp)
    refine ⟨e', he', h3, ?_⟩
    have h5 : Tendsto γ (𝓝[Icc (m / 2) t] s) (𝓝[U] γ s) := tendsto_nhdsWithin_iff.2
      ⟨(hγc s hs').mono_left (nhdsWithin_mono s fun w hw => hsub' w hw.1 (hw.2.trans h2.le)),
        eventually_nhdsWithin_of_forall fun w hw => hγU w (hsub' w hw.1 (hw.2.trans h2.le))⟩
    filter_upwards [h5.eventually h4, self_mem_nhdsWithin] with w hw hwI
    exact ⟨hw.1, hw.2.trans (hγF w (hsub' w hwI.1 (hwI.2.trans h2.le)))⟩
  exact hbefore (m / 2) (by linarith) (by linarith) (hSF.mem_sing_zero_of_le hm0 hle)

/-- **`F` extends at each point of `U` out of the rim of the head.** -/
theorem IsCoord.extendsAt (hM : IsSpacetime C) (hS : IsGoodRegion S D v R) (hF : IsCoord U S F Φ)
    (h0S : S = E0Spear.spear v R ∨ Disjoint U (singType M 0)) {x : M} (hxU : x ∈ U) (hr : v < E0.fcoord (F x) ∨ E0.rad (F x) < R) : ExtendsAt U F x := by
  rcases (E0.rad_nonneg (F x)).lt_or_eq with h0 | h0
  · refine hF.extendsAt_reg hS hxU ?_ h0
    by_contra h3
    obtain ⟨α, hα, h4⟩ := hM.isEManifold _ h3
    rcases (show 0 ≤ α from hα).lt_or_eq with h5 | rfl
    · exact hF.notMem_singType_pos hM hS hxU h0 hr h5 ⟨h3, h4⟩
    · exact hF.notMem_singType_zero hM hS h0S hxU h0 ⟨h3, h4⟩
  · exact hF.extendsAt_axis hM hS hxU h0.symm

end Regular

/-! ## 5. `F` is causal along a component that meets the interior -/

section Along

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}
  {U : Set M} {S D : Set E0} {v R : ℝ} {F : M → E0} {Φ : E0 → M}

/-- Where `F` extends, it is causal along the causal curves that stay in `U`. -/
theorem ExtendsAt.exists_le (hM : IsSpacetime C) {x : M} (h : ExtendsAt U F x) : ∃ W : Opens M, x ∈ W ∧
    ∀ (c : ℝ → M) (a b : ℝ), a ≤ b → C.CausalCurveOn ⊤ c a b → (∀ t ∈ Icc a b, c t ∈ U ∧ c t ∈ W) → E0.Le (F (c a)) (F (c b)) := by
  obtain ⟨e, he, hxe, hev⟩ := h
  obtain ⟨N, hN, hNs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hev
  obtain ⟨N', hN'N, hN'o, hxN'⟩ := mem_nhds_iff.1 hN
  set W : Opens M := ⟨N' ∩ e.source, hN'o.inter e.open_source⟩ with hW
  obtain ⟨V, -, hV⟩ := le_iff_of_chart hM he (U := W) inter_subset_right
  refine ⟨W, ⟨hxN', hxe⟩, fun c a b hab hc hin => ?_⟩
  have ha := hin a (left_mem_Icc.2 hab)
  have hb := hin b (right_mem_Icc.2 hab)
  have h1 : C.CausalCurveOn W c a b := Causal.CurveOn.restrict hc le_rfl le_rfl le_top fun t ht => (hin t ht).2
  have h2 := (hV _ ha.2 _ hb.2).1 (h1.le_of_le le_rfl hab le_rfl)
  rw [(hNs ⟨hN'N ha.2.1, ha.1⟩).2, (hNs ⟨hN'N hb.2.1, hb.1⟩).2] at h2
  exact E0.le_of_le h2

/-- The relation of `𝔼₀` is closed on each side. -/
theorem isClosed_le_left (x : E0) : IsClosed {y | E0.Le x y} := by
  have h := E0.isClosed_Jplus x
  have e : E0.causality.Jplus ⊤ {x} = {y | E0.Le x y} := by ext y; rw [Causal.Precausality.mem_Jplus_singleton, E0.le_top_iff]; rfl
  rwa [e] at h

theorem isClosed_le_right (x : E0) : IsClosed {y | E0.Le y x} := by
  have h := E0.isClosed_Jminus x
  have e : E0.causality.Jminus ⊤ {x} = {y | E0.Le y x} := by ext y; rw [Causal.Precausality.mem_Jminus_singleton, E0.le_top_iff]; rfl
  rwa [e] at h

variable {c : ℝ → M} {J : Set ℝ}

omit [SingularGXStructure 𝐆 𝐗 M] in
/-- After a point above the head. -/
theorem le_after (hc : C.CausalCurveIn ⊤ J c) (hJU : ∀ t ∈ J, c t ∈ U) (hFc : ContinuousOn (fun t => F (c t)) J)
    (hW : ∀ t ∈ J, v < E0.fcoord (F (c t)) → ∃ W : Opens M, c t ∈ W ∧ ∀ (c : ℝ → M) (a b : ℝ), a ≤ b → C.CausalCurveOn ⊤ c a b →
      (∀ t ∈ Icc a b, c t ∈ U ∧ c t ∈ W) → E0.Le (F (c a)) (F (c b))) (hcc : ContinuousOn c J)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t) (hv : v < E0.fcoord (F (c s))) : E0.Le (F (c s)) (F (c t)) := by
  have hsub : Icc s t ⊆ J := hc.ordConnected.out hs ht
  set A : Set ℝ := {r | E0.Le (F (c s)) (F (c r))} with hA
  have hcl : IsClosed (A ∩ Icc s t) := by
    rw [inter_comm]
    exact (hFc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_le_left (F (c s)))
  refine hcl.Icc_subset_of_forall_mem_nhdsWithin (show s ∈ A from E0.le_refl' _) (fun r hr => ?_) ⟨hst, le_rfl⟩
  have hrJ : r ∈ J := hsub ⟨hr.2.1, hr.2.2.le⟩
  have hrA : E0.Le (F (c s)) (F (c r)) := hr.1
  obtain ⟨W, hrW, hWle⟩ := hW r hrJ (hv.trans_le (E0SpearCurves.fcoord_le_of_le hrA))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hcc r hrJ (W.isOpen.mem_nhds hrW))
  filter_upwards [Ioo_mem_nhdsGT (show r < min (r + ε) t from lt_min (by linarith) hr.2.2)] with q hq
  have hq1 := hq.2.trans_le (min_le_left _ _)
  have hq2 := hq.2.trans_le (min_le_right _ _)
  have hqJ : q ∈ J := hsub ⟨hr.2.1.trans hq.1.le, hq2.le⟩
  refine hrA.trans (hWle c r q hq.1.le (hc.curve r hrJ q hqJ) fun w hw => ?_)
  have hwJ : w ∈ J := hc.ordConnected.out hrJ hqJ hw
  exact ⟨hJU w hwJ, hball ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hw.1, hw.2], hwJ⟩⟩

omit [SingularGXStructure 𝐆 𝐗 M] in
/-- Before a point with `r < R`. -/
theorem le_before (hc : C.CausalCurveIn ⊤ J c) (hJU : ∀ t ∈ J, c t ∈ U) (hFc : ContinuousOn (fun t => F (c t)) J)
    (hW : ∀ t ∈ J, E0.rad (F (c t)) < R → ∃ W : Opens M, c t ∈ W ∧ ∀ (c : ℝ → M) (a b : ℝ), a ≤ b → C.CausalCurveOn ⊤ c a b →
      (∀ t ∈ Icc a b, c t ∈ U ∧ c t ∈ W) → E0.Le (F (c a)) (F (c b))) (hcc : ContinuousOn c J)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t) (hv : E0.rad (F (c t)) < R) : E0.Le (F (c s)) (F (c t)) := by
  have hsub : ∀ r ∈ Icc (-t) (-s), -r ∈ J := fun r hr => hc.ordConnected.out hs ht ⟨by linarith [hr.2], by linarith [hr.1]⟩
  set A : Set ℝ := {r | E0.Le (F (c (-r))) (F (c t))} with hA
  have hcl : IsClosed (A ∩ Icc (-t) (-s)) := by
    rw [inter_comm]
    exact (hFc.comp continuous_neg.continuousOn hsub).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_le_right (F (c t)))
  have h1 := hcl.Icc_subset_of_forall_mem_nhdsWithin (show -t ∈ A by show E0.Le (F (c (- -t))) _; rw [neg_neg]; exact E0.le_refl' _)
    (fun r hr => ?_) (show -s ∈ Icc (-t) (-s) from ⟨by linarith, le_rfl⟩)
  · have h2 : E0.Le (F (c (- -s))) (F (c t)) := h1
    rwa [neg_neg] at h2
  have hrJ : -r ∈ J := hsub r ⟨hr.2.1, hr.2.2.le⟩
  have hrA : E0.Le (F (c (-r))) (F (c t)) := hr.1
  obtain ⟨W, hrW, hWle⟩ := hW (-r) hrJ ((E0Surgery.rad_le_of_le hrA).trans_lt hv)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hcc (-r) hrJ (W.isOpen.mem_nhds hrW))
  filter_upwards [Ioo_mem_nhdsGT (show r < min (r + ε) (-s) from lt_min (by linarith) hr.2.2)] with q hq
  have hq1 := hq.2.trans_le (min_le_left _ _)
  have hq2 := hq.2.trans_le (min_le_right _ _)
  have hqJ : -q ∈ J := hsub q ⟨hr.2.1.trans hq.1.le, hq2.le⟩
  refine (hWle c (-q) (-r) (by linarith [hq.1]) (hc.curve _ hqJ _ hrJ) fun w hw => ?_).trans hrA
  have hwJ : w ∈ J := hc.ordConnected.out hqJ hrJ hw
  exact ⟨hJU w hwJ, hball ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hw.1, hw.2], hwJ⟩⟩

omit [SingularGXStructure 𝐆 𝐗 M] in
/-- A causal curve over an interval is continuous. -/
theorem continuousOn_of_curve (hc : C.CausalCurveIn ⊤ J c) : ContinuousOn c J := by
  intro t ht N hN
  -- on each side there is a point of `J`, or none
  have key : ∀ a ∈ J, ∀ b ∈ J, a ≤ t → t ≤ b → ∀ᶠ s in 𝓝 t, s ∈ Icc a b → c s ∈ N := fun a ha b hb h1 h2 =>
    eventually_nhdsWithin_iff.1 (Causal.CurveOn.continuousOn C.isRelFamily_le (hc.curve a ha b hb) t ⟨h1, h2⟩ hN)
  have hR : ∀ᶠ s in 𝓝 t, s ∈ J → t ≤ s → c s ∈ N := by
    by_cases h : ∃ b ∈ J, t < b
    · obtain ⟨b, hb, htb⟩ := h
      filter_upwards [key t ht b hb le_rfl htb.le, Iio_mem_nhds htb] with s h1 h2 _ h3 using h1 ⟨h3, le_of_lt h2⟩
    · push Not at h
      exact Eventually.of_forall fun s hs h1 => by rw [le_antisymm (h s hs) h1]; exact mem_of_mem_nhds hN
  have hL : ∀ᶠ s in 𝓝 t, s ∈ J → s ≤ t → c s ∈ N := by
    by_cases h : ∃ a ∈ J, a < t
    · obtain ⟨a, ha, hat⟩ := h
      filter_upwards [key a ha t ht hat.le le_rfl, Ioi_mem_nhds hat] with s h1 h2 _ h3 using h1 ⟨le_of_lt h2, h3⟩
    · push Not at h
      exact Eventually.of_forall fun s hs h1 => by rw [le_antisymm h1 (h s hs)]; exact mem_of_mem_nhds hN
  rw [mem_map, mem_nhdsWithin_iff_eventually]
  filter_upwards [hR, hL] with s h1 h2 hs
  exact (le_total t s).elim (h1 hs) (h2 hs)

/-- **`F ∘ c` is increasing for the relation of `𝔼₀` on the whole of `J`**, if `c` is a causal curve in `U` over `J` that meets the interior of
`U`; so the curve does not meet the rim of the head. -/
theorem IsCoord.le_of_meets (hM : IsSpacetime C) (hS : IsGoodRegion S D v R) (hF : IsCoord U S F Φ)
    (h0S : S = E0Spear.spear v R ∨ Disjoint U (singType M 0)) (hc : C.CausalCurveIn ⊤ J c) (hJU : ∀ t ∈ J, c t ∈ U) (hm : ∃ t ∈ J, c t ∈ interior U) :
    ContinuousOn (fun t => F (c t)) J ∧ ∀ s ∈ J, ∀ t ∈ J, s ≤ t → E0.Le (F (c s)) (F (c t)) := by
  obtain ⟨t₀, ht₀, h₀⟩ := hm
  have hcc : ContinuousOn c J := continuousOn_of_curve hc
  have hFc : ContinuousOn (fun t => F (c t)) J := hF.cont.comp hcc hJU
  have hloc : ∀ t ∈ J, (v < E0.fcoord (F (c t)) ∨ E0.rad (F (c t)) < R) → _ := fun t ht h =>
    (hF.extendsAt hM hS h0S (hJU t ht) h).exists_le hM
  have h1 := (hS.region.mem_interior _).1 ((hF.mem_interior _ (hJU t₀ ht₀)).1 h₀)
  have hA : ∀ s ∈ J, ∀ t ∈ J, s ≤ t → v < E0.fcoord (F (c s)) → E0.Le (F (c s)) (F (c t)) := fun s hs t ht hst hv =>
    le_after hc hJU hFc (fun t ht h => hloc t ht (Or.inl h)) hcc hs ht hst hv
  have hB : ∀ s ∈ J, ∀ t ∈ J, s ≤ t → E0.rad (F (c t)) < R → E0.Le (F (c s)) (F (c t)) := fun s hs t ht hst hv =>
    le_before hc hJU hFc (fun t ht h => hloc t ht (Or.inr h)) hcc hs ht hst hv
  refine ⟨hFc, fun s hs t ht hst => ?_⟩
  rcases le_total t₀ s with h2 | h2
  · exact hA s hs t ht hst (h1.1.trans_le (E0SpearCurves.fcoord_le_of_le (hA t₀ ht₀ s hs h2 h1.1)))
  rcases le_total t t₀ with h3 | h3
  · exact hB s hs t ht hst ((E0Surgery.rad_le_of_le (hB t ht t₀ ht₀ h3 h1.2.1)).trans_lt h1.2.1)
  · exact (hB s hs t₀ ht₀ h2 h1.2.1).trans (hA t₀ ht₀ t ht h3 h1.1)

end Along

/-! ## 6. The ends of the component -/

section Ends

variable {X : Type u} [TopologicalSpace X] {c : ℝ → X} {I J : Set ℝ} {A : Set X}

/-- `J` is a component of `{t ∈ I | c t ∈ A}`: an interval in it that contains each interval in it which it meets. -/
structure IsPiece (c : ℝ → X) (I : Set ℝ) (A : Set X) (J : Set ℝ) : Prop where
  subset : J ⊆ I
  mem : ∀ t ∈ J, c t ∈ A
  ord : J.OrdConnected
  nonempty : J.Nonempty
  maximal : ∀ K : Set ℝ, K.OrdConnected → K ⊆ I → (∀ t ∈ K, c t ∈ A) → (K ∩ J).Nonempty → K ⊆ J

omit [TopologicalSpace X] in
theorem isPiece_component {t₀ : ℝ} (ht₀ : t₀ ∈ I) (h₀ : c t₀ ∈ A) : IsPiece c I A (connectedComponentIn (I ∩ c ⁻¹' A) t₀) := by
  have hm : t₀ ∈ I ∩ c ⁻¹' A := ⟨ht₀, h₀⟩
  refine ⟨fun t ht => (connectedComponentIn_subset _ _ ht).1, fun t ht => (connectedComponentIn_subset _ _ ht).2,
    isPreconnected_iff_ordConnected.1 isPreconnected_connectedComponentIn, ⟨t₀, mem_connectedComponentIn hm⟩, ?_⟩
  rintro K hK hKI hKA ⟨t, htK, htJ⟩
  rw [connectedComponentIn_eq htJ]
  exact (isPreconnected_iff_ordConnected.2 hK).subset_connectedComponentIn htK fun s hs => ⟨hKI hs, hKA s hs⟩

theorem ordConnected_neg {K : Set ℝ} (h : K.OrdConnected) : (-K).OrdConnected :=
  ⟨fun _ hx _ hy _ hz => h.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩

omit [TopologicalSpace X] in
theorem IsPiece.neg (h : IsPiece c I A J) : IsPiece (fun t => c (-t)) (-I) A (-J) where
  subset _ ht := h.subset ht
  mem t ht := h.mem (-t) ht
  ord := ordConnected_neg h.ord
  nonempty := by obtain ⟨t, ht⟩ := h.nonempty; exact ⟨-t, by simpa using ht⟩
  maximal K hK hKI hKA hne := by
    obtain ⟨t, ht, htJ⟩ := hne
    have h1 := h.maximal (-K) (ordConnected_neg hK) (fun s hs => by simpa using hKI hs)
      (fun s hs => by simpa using hKA (-s) hs) ⟨-t, by simpa using ht, htJ⟩
    exact fun s hs => h1 (show -s ∈ -K by simpa using hs)

theorem hasFutureEnd_neg {q : X} (h : HasFutureEnd c J q) : HasPastEnd (fun t => c (-t)) (-J) q := fun N hN => by
  obtain ⟨t₀, ht₀, h'⟩ := h N hN
  exact ⟨-t₀, by simpa using ht₀, fun t ht htt => h' (-t) ht (by linarith)⟩

theorem hasPastEnd_neg {q : X} (h : HasPastEnd (fun t => c (-t)) (-J) q) : HasFutureEnd c J q := fun N hN => by
  obtain ⟨t₀, ht₀, h'⟩ := h N hN
  exact ⟨-t₀, ht₀, fun t ht htt => by simpa using h' (-t) (by simpa using ht) (by linarith)⟩

/-- **A component has a first point as soon as the curve has a limit in `A` at its lower end**, if the curve itself has no past end in `A`. -/
theorem IsPiece.exists_isLeast [T2Space X] (h : IsPiece c I A J) (hI : I.OrdConnected) (hc : ContinuousOn c I) (hE : ∀ q ∈ A, ¬ HasPastEnd c I q)
    {y : X} (hy : y ∈ A) (hq : HasPastEnd c J y) : ∃ a, IsLeast J a ∧ c a = y := by
  have hval : ∀ a, (∀ N ∈ 𝓝 y, ∀ N' ∈ 𝓝 (c a), ∃ t, c t ∈ N ∧ c t ∈ N') → c a = y := fun a ha => by
    by_contra hne
    obtain ⟨O, O', hO, hO', h1, h2, h3⟩ := t2_separation hne
    obtain ⟨t, h4, h5⟩ := ha O' (hO'.mem_nhds h2) O (hO.mem_nhds h1)
    exact h3.le_bot ⟨h5, h4⟩
  obtain ⟨t₁, ht₁⟩ := h.nonempty
  by_cases hmin : ∃ a, IsLeast J a
  · obtain ⟨a, ha⟩ := hmin
    refine ⟨a, ha, hval a fun N hN N' hN' => ?_⟩
    obtain ⟨t₀, ht₀, h'⟩ := hq N hN
    exact ⟨a, h' a ha.1 (ha.2 ht₀), mem_of_mem_nhds hN'⟩
  by_cases hs : ∃ s ∈ I, ∀ t ∈ J, s < t
  · exfalso
    obtain ⟨s, hsI, hs⟩ := hs
    have hbdd : BddBelow J := ⟨s, fun t ht => (hs t ht).le⟩
    set a := sInf J with ha
    have haI : a ∈ I := hI.out hsI (h.subset ht₁) ⟨le_csInf h.nonempty fun t ht => (hs t ht).le, csInf_le hbdd ht₁⟩
    have haJ : a ∉ J := fun h1 => hmin ⟨a, h1, fun t ht => csInf_le hbdd ht⟩
    have hca : c a = y := hval a fun N hN N' hN' => by
      obtain ⟨t₀, ht₀, h'⟩ := hq N hN
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hc a haI hN')
      obtain ⟨t, ht, hta⟩ := exists_lt_of_csInf_lt h.nonempty (show sInf J < min (a + ε) t₀ from lt_min (by linarith)
        (lt_of_le_of_ne (csInf_le hbdd ht₀) fun e => haJ (by rw [ha, e]; exact ht₀)))
      have h1 := csInf_le hbdd ht
      refine ⟨t, h' t ht (hta.le.trans (min_le_right _ _)), hball ⟨?_, h.subset ht⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hta.trans_le (min_le_left _ _)]
    refine haJ (h.maximal (Icc a t₁) ordConnected_Icc (hI.out haI (h.subset ht₁)) (fun t ht => ?_) ⟨t₁, ⟨csInf_le hbdd ht₁, le_rfl⟩, ht₁⟩
      ⟨le_rfl, csInf_le hbdd ht₁⟩)
    rcases ht.1.eq_or_lt with h1 | h1
    · rw [← h1, hca]; exact hy
    · obtain ⟨t', ht', h2⟩ := exists_lt_of_csInf_lt h.nonempty (show sInf J < t from h1)
      exact h.mem t (h.ord.out ht' ht₁ ⟨h2.le, ht.2⟩)
  · exfalso
    push Not at hs
    refine hE y hy fun N hN => ?_
    obtain ⟨t₀, ht₀, h'⟩ := hq N hN
    refine ⟨t₀, h.subset ht₀, fun t ht htt => ?_⟩
    obtain ⟨t', ht', h1⟩ := hs t ht
    exact h' t (h.ord.out ht' ht₀ ⟨h1, htt⟩) htt

theorem IsPiece.exists_isGreatest [T2Space X] (h : IsPiece c I A J) (hI : I.OrdConnected) (hc : ContinuousOn c I) (hE : ∀ q ∈ A, ¬ HasFutureEnd c I q)
    {y : X} (hy : y ∈ A) (hq : HasFutureEnd c J y) : ∃ a, IsGreatest J a ∧ c a = y := by
  obtain ⟨a, ha, hay⟩ := h.neg.exists_isLeast (ordConnected_neg hI) (hc.comp continuous_neg.continuousOn fun _ ht => ht)
    (fun q hqA hq => hE q hqA (hasPastEnd_neg hq)) hy (hasFutureEnd_neg hq)
  exact ⟨-a, ⟨ha.1, fun t ht => by have := ha.2 (show -t ∈ -J by simpa using ht); linarith⟩, hay⟩

/-- **A component for an open set has no end in it.** -/
theorem IsPiece.hasPastEnd_false [T2Space X] (h : IsPiece c I A J) (hA : IsOpen A) (hI : I.OrdConnected) (hc : ContinuousOn c I)
    (hE : ∀ q ∈ A, ¬ HasPastEnd c I q) {y : X} (hy : y ∈ A) : ¬ HasPastEnd c J y := by
  intro hq
  obtain ⟨a, ha, -⟩ := h.exists_isLeast hI hc hE hy hq
  have haI := h.subset ha.1
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hc a haI (hA.mem_nhds (h.mem a ha.1)))
  have h1 : Ioc (a - ε) a ∩ I ⊆ J := h.maximal _ (ordConnected_Ioc.inter hI) inter_subset_right (fun t ht => hball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1.1, ht.1.2], ht.2⟩) ⟨a, ⟨⟨by linarith, le_rfl⟩, haI⟩, ha.1⟩
  have h2 : ∀ t ∈ I, a ≤ t := fun t ht => by
    by_contra h3
    push Not at h3
    have h4 : max t (a - ε / 2) ∈ I := hI.out ht haI ⟨le_max_left _ _, max_le h3.le (by linarith)⟩
    have h5 : max t (a - ε / 2) < a := max_lt h3 (by linarith)
    exact absurd (ha.2 (h1 ⟨⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), h5.le⟩, h4⟩)) (not_le.2 h5)
  exact hE (c a) (h.mem a ha.1) fun N hN => ⟨a, haI, fun t ht hta => by rw [le_antisymm hta (h2 t ht)]; exact mem_of_mem_nhds hN⟩

theorem IsPiece.hasFutureEnd_false [T2Space X] (h : IsPiece c I A J) (hA : IsOpen A) (hI : I.OrdConnected) (hc : ContinuousOn c I)
    (hE : ∀ q ∈ A, ¬ HasFutureEnd c I q) {y : X} (hy : y ∈ A) : ¬ HasFutureEnd c J y := fun hq =>
  h.neg.hasPastEnd_false hA (ordConnected_neg hI) (hc.comp continuous_neg.continuousOn fun _ ht => ht)
    (fun q hqA hq => hE q hqA (hasPastEnd_neg hq)) hy (hasFutureEnd_neg hq)

end Ends

/-! ## 7. The theorem, in coordinates -/

section Main

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}
  {U : Set M} {S D : Set E0} {v R : ℝ} {F : M → E0} {Φ : E0 → M} {c : ℝ → M} {I J : Set ℝ}

theorem le_antisymm0 {x y : E0} (h : E0.Le x y) (h' : E0.Le y x) : x = y := E0.isCausal (E0.le_top_iff.2 h) (E0.le_top_iff.2 h')

/-- An end point of `F ∘ c` in `S` is one of `c` in `U`. -/
theorem IsCoord.hasPastEnd (hF : IsCoord U S F Φ) (hJU : ∀ t ∈ J, c t ∈ U) {q : E0} (hq : q ∈ S)
    (h : E0SpearCurves.HasPastEnd (F ∘ c) J q) : HasPastEnd c J (Φ q) := fun N hN => by
  obtain ⟨N', hN', hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hF.inv_cont q hq hN)
  obtain ⟨t₀, ht₀, h'⟩ := h N' hN'
  refine ⟨t₀, ht₀, fun t ht htt => ?_⟩
  have h1 : Φ (F (c t)) ∈ N := hsub ⟨h' t ht htt, hF.maps (hJU t ht)⟩
  rwa [hF.left_inv _ (hJU t ht)] at h1

/-- The same at the future end. -/
theorem IsCoord.hasFutureEnd (hF : IsCoord U S F Φ) (hJU : ∀ t ∈ J, c t ∈ U) {q : E0} (hq : q ∈ S)
    (h : E0SpearCurves.HasFutureEnd (F ∘ c) J q) : HasFutureEnd c J (Φ q) := fun N hN => by
  obtain ⟨N', hN', hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hF.inv_cont q hq hN)
  obtain ⟨t₀, ht₀, h'⟩ := h N' hN'
  refine ⟨t₀, ht₀, fun t ht htt => ?_⟩
  have h1 : Φ (F (c t)) ∈ N := hsub ⟨h' t ht htt, hF.maps (hJU t ht)⟩
  rwa [hF.left_inv _ (hJU t ht)] at h1

/-- **The remark, in coordinates**: a component of the trace on `U` of a causal curve without end in `U`, that meets the interior of `U`. -/
theorem IsCoord.isSpearCurve (hM : IsSpacetime C) (hS : IsGoodRegion S D v R) (hF : IsCoord U S F Φ)
    (h0S : S = E0Spear.spear v R ∨ Disjoint U (singType M 0)) (hc : C.CausalCurveIn ⊤ I c) (hE : NoEndIn c I U) (hJ : IsPiece c I U J)
    (hm : ∃ t ∈ J, c t ∈ interior U) : E0SpearCurves.IsSpearCurve S (F ∘ c) J := by
  haveI := hM.t2
  have hcI := continuousOn_of_curve hc
  have hcJ : C.CausalCurveIn ⊤ J c := causalCurveIn_mono hc hJ.subset hJ.nonempty hJ.ord
  have hEp : ∀ q ∈ U, ¬ HasPastEnd c I q := fun q hq => (hE q hq).1
  have hEf : ∀ q ∈ U, ¬ HasFutureEnd c I q := fun q hq => (hE q hq).2
  obtain ⟨hFc, hle⟩ := hF.le_of_meets hM hS h0S hcJ hJ.mem hm
  have hmaps : MapsTo (F ∘ c) J S := fun t ht => hF.maps (hJ.mem t ht)
  have hint : ∀ t ∈ J, (c t ∈ interior U ↔ (F ∘ c) t ∈ interior S) := fun t ht => hF.mem_interior _ (hJ.mem t ht)
  refine ⟨E0SpearCurves.causalCurveIn_of_mono hJ.nonempty hJ.ord hFc (fun s hs t ht h => hle s hs t ht h.le) fun _ _ => trivial, hmaps, ?_, ?_⟩
  · -- closed in `S`
    refine isClosed_induced_iff.2 ⟨closure ((F ∘ c) '' J), isClosed_closure, ?_⟩
    ext ⟨q, hqS⟩
    refine ⟨fun hq => ?_, fun hq => subset_closure hq⟩
    have hq' : q ∈ closure ((F ∘ c) '' J) := hq
    show q ∈ (F ∘ c) '' J
    by_contra hqn
    have hdich : (∀ a ∈ J, q ∈ closure ((F ∘ c) '' (J ∩ Iic a))) ∨ ∀ b ∈ J, q ∈ closure ((F ∘ c) '' (J ∩ Ici b)) := by
      by_contra hno
      push Not at hno
      obtain ⟨⟨a, ha, h1⟩, b, hb, h2⟩ := hno
      have h3 : IsClosed ((F ∘ c) '' Icc a b) := (isCompact_Icc.image_of_continuousOn (hFc.mono (hJ.ord.out ha hb))).isClosed
      have h4 : (F ∘ c) '' J ⊆ (F ∘ c) '' (J ∩ Iic a) ∪ (F ∘ c) '' (J ∩ Ici b) ∪ (F ∘ c) '' Icc a b := by
        rintro _ ⟨t, ht, rfl⟩
        rcases le_total t a with h5 | h5
        · exact Or.inl (Or.inl ⟨t, ⟨ht, h5⟩, rfl⟩)
        rcases le_total b t with h6 | h6
        · exact Or.inl (Or.inr ⟨t, ⟨ht, h6⟩, rfl⟩)
        · exact Or.inr ⟨t, ⟨h5, h6⟩, rfl⟩
      have h5 := closure_mono h4 hq'
      rw [closure_union, closure_union, h3.closure_eq] at h5
      rcases h5 with (h5 | h5) | ⟨t, ht, h5⟩
      · exact h1 h5
      · exact h2 h5
      · exact hqn ⟨t, hJ.ord.out ha hb ht, h5⟩
    rcases hdich with h1 | h1
    · have h2 : ∀ a ∈ J, E0.Le q ((F ∘ c) a) := fun a ha =>
        closure_minimal (by rintro _ ⟨t, ⟨ht, hta⟩, rfl⟩; exact hle t ht a ha hta) (isClosed_le_right ((F ∘ c) a)) (h1 a ha)
      obtain ⟨q', hq'e⟩ := E0SpearCurves.exists_hasPastEnd hJ.nonempty hle ⟨v, fun t ht => E0SpearCurves.fst_ge_of_fcoord
        ((hS.region.mem_iff _).1 (hmaps ht)).1⟩
      obtain ⟨t₁, ht₁⟩ := hJ.nonempty
      have h3 : E0.Le q q' := hq'e.mem_of_isClosed (isClosed_le_left q) ht₁ fun t ht _ => h2 t ht
      have h4 : E0.Le q' q := closure_minimal (by
        rintro _ ⟨t, ht, rfl⟩
        exact hq'e.mem_of_isClosed (isClosed_le_right _) ht fun s hs hst => hle s hs t ht hst) (isClosed_le_left q') hq'
      obtain rfl := le_antisymm0 h3 h4
      obtain ⟨a, ha, hac⟩ := hJ.exists_isLeast hc.ordConnected hcI hEp (hF.inv_mem hqS) (hF.hasPastEnd hJ.mem hqS hq'e)
      exact hqn ⟨a, ha.1, by show F (c a) = q; rw [hac, hF.right_inv q hqS]⟩
    · have h2 : ∀ a ∈ J, E0.Le ((F ∘ c) a) q := fun a ha =>
        closure_minimal (by rintro _ ⟨t, ⟨ht, hta⟩, rfl⟩; exact hle a ha t ht hta) (isClosed_le_left ((F ∘ c) a)) (h1 a ha)
      obtain ⟨q', hq'e⟩ := E0SpearCurves.exists_hasFutureEnd hJ.nonempty hle ⟨q.1, fun t ht => E0Surgery.fst_le_of_le (h2 t ht)⟩
      obtain ⟨t₁, ht₁⟩ := hJ.nonempty
      have h3 : E0.Le q' q := hq'e.mem_of_isClosed (isClosed_le_right q) ht₁ fun t ht _ => h2 t ht
      have h4 : E0.Le q q' := closure_minimal (by
        rintro _ ⟨t, ht, rfl⟩
        exact hq'e.mem_of_isClosed (isClosed_le_left _) ht fun s hs hst => hle t ht s hs hst) (isClosed_le_right q') hq'
      obtain rfl := le_antisymm0 h3 h4
      obtain ⟨a, ha, hac⟩ := hJ.exists_isGreatest hc.ordConnected hcI hEf (hF.inv_mem hqS) (hF.hasFutureEnd hJ.mem hqS hq'e)
      exact hqn ⟨a, ha.1, by show F (c a) = q'; rw [hac, hF.right_inv q' hqS]⟩
  · -- inextendible in the interior
    set J' := J ∩ (F ∘ c) ⁻¹' interior S with hJ'
    have hJ'U : ∀ t ∈ J', c t ∈ interior U := fun t ht => (hint t ht.1).2 ht.2
    have hord : J'.OrdConnected := ⟨fun a ha b hb t ht => by
      have htJ := hJ.ord.out ha.1 hb.1 ht
      have h1 := (hS.region.mem_interior _).1 ha.2
      have h2 := (hS.region.mem_interior _).1 hb.2
      exact ⟨htJ, (hS.region.mem_interior _).2 ⟨h1.1.trans_le (E0SpearCurves.fcoord_le_of_le (hle a ha.1 t htJ ht.1)),
        (E0Surgery.rad_le_of_le (hle t htJ b hb.1 ht.2)).trans_lt h2.2.1, ((hS.region.mem_iff _).1 (hmaps htJ)).2⟩⟩⟩
    have hne : J'.Nonempty := by obtain ⟨t, ht, h⟩ := hm; exact ⟨t, ht, (hint t ht).1 h⟩
    have hP : IsPiece c I (interior U) J' := ⟨fun t ht => hJ.subset ht.1, hJ'U, hord, hne, fun K hK hKI hKA hKn t ht => by
      obtain ⟨s, hs, hsJ⟩ := hKn
      have htJ := hJ.maximal K hK hKI (fun t ht => interior_subset (hKA t ht)) ⟨s, hs, hsJ.1⟩ ht
      exact ⟨htJ, (hint t htJ).1 (hKA t ht)⟩⟩
    refine E0SpearCurves.inextensible_iff_no_end.2 ⟨E0SpearCurves.causalCurveIn_of_mono hne hord (hFc.mono inter_subset_left)
      (fun s hs t ht h => hle s hs.1 t ht.1 h.le) fun t ht => ht.2, fun q hq => ?_⟩
    have hqS : q ∈ S := interior_subset hq
    have hqU : Φ q ∈ interior U := (hF.mem_interior _ (hF.inv_mem hqS)).2 (by rw [hF.right_inv q hqS]; exact hq)
    exact ⟨fun h => hP.hasPastEnd_false isOpen_interior hc.ordConnected hcI (fun q hq => hEp q (interior_subset hq)) hqU (hF.hasPastEnd (fun t ht => hJ.mem t ht.1) hqS h),
      fun h => hP.hasFutureEnd_false isOpen_interior hc.ordConnected hcI (fun q hq => hEf q (interior_subset hq)) hqU (hF.hasFutureEnd (fun t ht => hJ.mem t ht.1) hqS h)⟩

/-- For a singular isomorphism `φ` onto the good region `S`: the component of the trace on `U` through `c t₀` satisfies the hypotheses if and
only if it meets the interior of `U`. -/
theorem isSpearCurve_iff_of_region (hM : IsSpacetime C) (hS : IsGoodRegion S D v R) {φ : U ≃ₜ (co ⁻¹' S : Set Mod0)} (hφ : IsSingIso φ)
    (h0S : S = E0Spear.spear v R ∨ Disjoint U (singType M 0)) (hc : C.CausalCurveIn ⊤ I c) (hE : NoEndIn c I U) (hJ : IsPiece c I U J) :
    E0SpearCurves.IsSpearCurve S (coord φ ∘ c) J ↔ ∃ t ∈ J, c t ∈ interior U := by
  have hne : (interior S).Nonempty := by
    obtain ⟨t, ht⟩ := hJ.nonempty
    have h1 : co (φ ⟨c t, hJ.mem t ht⟩) ∈ S := (φ ⟨c t, hJ.mem t ht⟩).2
    exact closure_nonempty_iff.1 ⟨_, hS.dense h1⟩
  obtain ⟨Φ, hF⟩ := exists_isCoord hM hφ hne
  refine ⟨fun h => ?_, hF.isSpearCurve hM hS h0S hc hE hJ⟩
  obtain ⟨t, ht, h1⟩ := (E0SpearCurves.inextensible_iff_no_end.1 h.inextendible).1.nonempty
  exact ⟨t, ht, (hF.mem_interior _ (hJ.mem t ht)).2 h1⟩

end Main

/-! ## 8. `btzrem:curve_spear` -/

section Statements

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}
  {U : Set M} {v R : ℝ} {c : ℝ → M} {I : Set ℝ}

/-- **Spears, for every `𝔼_{≥0}`-manifold `M`**, with no condition of causality. `φ : U → J⁺((v,0,0)) ∩ {r ≤ R}` is a singular isomorphism, `c` a causal
curve of `M` without end in `U`, `J` the component through `t₀` of `{t ∈ I : c(t) ∈ U}`. The curve `φ ∘ c` over `J` satisfies the hypotheses of the lemmas
(l.886) **if and only if** it meets the interior of `U`. -/
theorem isSpearCurve_spear_iff (hM : IsSpacetime C) (hR : 0 < R) {φ : U ≃ₜ spear v R} (hφ : IsSingIso φ) (hc : C.CausalCurveIn ⊤ I c)
    (hE : NoEndIn c I U) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (h₀ : c t₀ ∈ U) :
    E0SpearCurves.IsSpearCurve (E0Spear.spear v R) (coord φ ∘ c) (connectedComponentIn (I ∩ c ⁻¹' U) t₀) ↔
      ∃ t ∈ connectedComponentIn (I ∩ c ⁻¹' U) t₀, c t ∈ interior U :=
  isSpearCurve_iff_of_region hM (isGoodRegion_spear v hR) hφ (Or.inl rfl) hc hE (isPiece_component ht₀ h₀)

/-- In an `𝔼_{>0}`-manifold there is no BTZ point. -/
theorem singType_zero_eq_empty (hM : IsSpacetime C) (hP : BTZType.IsEManifold M {β | 0 < β}) : singType M 0 = ∅ :=
  eq_empty_of_forall_notMem fun x hx => by
    haveI := hM.isEManifold.locallyConnectedSpace
    obtain ⟨α, hα, h⟩ := hP x hx.1
    exact (ne_of_gt (show 0 < α from hα)) (h.unique hx.1 hx.2)

/-- **Blunt spears, for every `𝔼_{≥0}`-manifold `M`**, the hypotheses being those of l.898: `U` has no BTZ point of `M`, as `U* = reg_{>0}(U)` in
l.621–626; in an `𝔼_{>0}`-manifold there is none (`singType_zero_eq_empty`). -/
theorem isSpearCurve_bspear_iff (hM : IsSpacetime C) (h0 : Disjoint U (singType M 0)) (hR : 0 < R) {φ : U ≃ₜ bspear v R} (hφ : IsSingIso φ)
    (hc : C.CausalCurveIn ⊤ I c) (hE : NoEndIn c I U) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (h₀ : c t₀ ∈ U) :
    E0SpearCurves.IsSpearCurve (E0BluntSpear.bspear v R) (coord φ ∘ c) (connectedComponentIn (I ∩ c ⁻¹' U) t₀) ↔
      ∃ t ∈ connectedComponentIn (I ∩ c ⁻¹' U) t₀, c t ∈ interior U := by
  have key : ∀ (T : Set Mod0) (_ : T = co ⁻¹' E0BluntSpear.bspear v R) (φ : U ≃ₜ T), IsSingIso φ →
      (E0SpearCurves.IsSpearCurve (E0BluntSpear.bspear v R) (coord φ ∘ c) (connectedComponentIn (I ∩ c ⁻¹' U) t₀) ↔
        ∃ t ∈ connectedComponentIn (I ∩ c ⁻¹' U) t₀, c t ∈ interior U) := by
    rintro T rfl φ hφ
    exact isSpearCurve_iff_of_region hM (isGoodRegion_bspear v hR) hφ (Or.inr h0) hc hE (isPiece_component ht₀ h₀)
  exact key _ (bspear_eq_preimage v R) φ hφ

omit [SingularGXStructure 𝐆 𝐗 M] in
/-- **The components of the set `c ∩ U`**, in a strongly causal `M`: they are the images of the components in the parameter. If `M` is not causal this
can fail: two arcs of `c` in `U` can cross, and their union is then in one component. -/
theorem image_component (hs : C.StronglyCausal) [T2Space M] (hc : C.CausalCurveIn ⊤ I c) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (h₀ : c t₀ ∈ U) :
    connectedComponentIn (c '' I ∩ U) (c t₀) = c '' connectedComponentIn (I ∩ c ⁻¹' U) t₀ := by
  set J := connectedComponentIn (I ∩ c ⁻¹' U) t₀
  have hJ : IsPiece c I U J := isPiece_component ht₀ h₀
  have ht₀J : t₀ ∈ J := mem_connectedComponentIn ⟨ht₀, h₀⟩
  have hx : c t₀ ∈ c '' I ∩ U := ⟨⟨t₀, ht₀, rfl⟩, h₀⟩
  refine Subset.antisymm ?_ ?_
  · intro z hz
    obtain ⟨⟨t, ht, rfl⟩, htU⟩ := connectedComponentIn_subset _ _ hz
    by_contra hn
    have htJ : t ∉ J := fun h => hn ⟨t, h, rfl⟩
    -- between `t₀` and `t` the curve leaves `U`
    have hs : ∃ s ∈ I, c s ∉ U ∧ ((t₀ ≤ s ∧ s ≤ t) ∨ (t ≤ s ∧ s ≤ t₀)) := by
      by_contra hno
      push Not at hno
      rcases le_total t₀ t with h | h
      · exact htJ (hJ.maximal (Icc t₀ t) ordConnected_Icc (hc.ordConnected.out ht₀ ht) (fun s hs => by
          by_contra h1; exact absurd hs.2 (not_le.2 ((hno s (hc.ordConnected.out ht₀ ht hs) h1).1 hs.1))) ⟨t₀, ⟨le_rfl, h⟩, ht₀J⟩ ⟨h, le_rfl⟩)
      · exact htJ (hJ.maximal (Icc t t₀) ordConnected_Icc (hc.ordConnected.out ht ht₀) (fun s hs => by
          by_contra h1; exact absurd hs.2 (not_le.2 ((hno s (hc.ordConnected.out ht ht₀ hs) h1).2 hs.1))) ⟨t₀, ⟨h, le_rfl⟩, ht₀J⟩ ⟨le_rfl, h⟩)
    obtain ⟨s, hsI, hsU, hst⟩ := hs
    have hle : ∀ {a b : ℝ}, a ∈ I → b ∈ I → a ≤ b → C.le ⊤ (c a) (c b) := fun ha hb hab => hc.le_of_le ha hb hab
    -- a point of the component is not a limit of points of `c` on the other side of `s`: a causally convex neighbourhood would contain `c s`
    have hsep : ∀ w ∈ connectedComponentIn (c '' I ∩ U) (c t₀), ∃ V ∈ 𝓝 w, ∀ r ∈ I, ∀ r' ∈ I, r ≤ s → s ≤ r' → c r ∈ V → c r' ∉ V := fun w hw => by
      have hne : w ≠ c s := fun e => hsU (e ▸ (connectedComponentIn_subset _ _ hw).2)
      obtain ⟨V, hV, hVs, hVc⟩ := hs w _ (isOpen_ne.mem_nhds hne)
      exact ⟨V, hV, fun r hr r' hr' h1 h2 h3 h4 =>
        hVs (hVc.2 _ h3 _ h4 (Causal.Precausality.mem_diamond.2 ⟨hle hr hsI h1, hle hsI hr' h2⟩)) rfl⟩
    have hcov : connectedComponentIn (c '' I ∩ U) (c t₀) ⊆ closure (c '' (I ∩ Iic s)) ∪ closure (c '' (I ∩ Ici s)) := fun w hw => by
      obtain ⟨⟨r, hr, rfl⟩, -⟩ := connectedComponentIn_subset _ _ hw
      rcases le_total r s with h | h
      · exact Or.inl (subset_closure ⟨r, ⟨hr, h⟩, rfl⟩)
      · exact Or.inr (subset_closure ⟨r, ⟨hr, h⟩, rfl⟩)
    have hmeet := isPreconnected_closed_iff.1 (isPreconnected_connectedComponentIn (x := c t₀) (F := c '' I ∩ U)) _ _
      isClosed_closure isClosed_closure hcov
    have hx' := mem_connectedComponentIn hx
    obtain ⟨w, hw, hw1, hw2⟩ : (connectedComponentIn (c '' I ∩ U) (c t₀) ∩ (closure (c '' (I ∩ Iic s)) ∩ closure (c '' (I ∩ Ici s)))).Nonempty := by
      rcases hst with h | h
      · exact hmeet ⟨_, hx', subset_closure ⟨_, ⟨ht₀, h.1⟩, rfl⟩⟩ ⟨_, hz, subset_closure ⟨_, ⟨ht, h.2⟩, rfl⟩⟩
      · exact hmeet ⟨_, hz, subset_closure ⟨_, ⟨ht, h.1⟩, rfl⟩⟩ ⟨_, hx', subset_closure ⟨_, ⟨ht₀, h.2⟩, rfl⟩⟩
    obtain ⟨V, hV, hVn⟩ := hsep w hw
    obtain ⟨_, h1, r, ⟨hr, hrs⟩, rfl⟩ := mem_closure_iff_nhds.1 hw1 V hV
    obtain ⟨_, h2, r', ⟨hr', hrs'⟩, rfl⟩ := mem_closure_iff_nhds.1 hw2 V hV
    exact hVn r hr r' hr' hrs hrs' h1 h2
  · refine ((isPreconnected_iff_ordConnected.2 hJ.ord).image c ((continuousOn_of_curve hc).mono hJ.subset)).subset_connectedComponentIn ⟨t₀, ht₀J, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨⟨t, hJ.subset ht, rfl⟩, hJ.mem t ht⟩

variable (C) in
/-- **The words of l.913 with « that meet `Int(S)` »**, for `S` a spear or a blunt spear of `𝔼₀`, `T` the same set in the model, `φ : U → T`: each
connected component `K` of the set `c ∩ U` that meets the interior of `U` is the arc of `c` over an interval `J`, and the curve `φ ∘ c` over `J` satisfies
the hypotheses on the curve of l.886, resp. l.898. -/
def RemarkFor (U : Set M) {T : Set Mod0} (φ : U ≃ₜ T) (S : Set E0) : Prop :=
  ∀ (I : Set ℝ) (c : ℝ → M), C.Inextensible ⊤ I c → ∀ x ∈ c '' I ∩ U, (connectedComponentIn (c '' I ∩ U) x ∩ interior U).Nonempty →
    ∃ J ⊆ I, c '' J = connectedComponentIn (c '' I ∩ U) x ∧ E0SpearCurves.IsSpearCurve S (coord φ ∘ c) J

variable (C) in
/-- **The words of l.913 as printed**: each connected component. -/
def PrintedFor (U : Set M) {T : Set Mod0} (φ : U ≃ₜ T) (S : Set E0) : Prop :=
  ∀ (I : Set ℝ) (c : ℝ → M), C.Inextensible ⊤ I c → ∀ x ∈ c '' I ∩ U,
    ∃ J ⊆ I, c '' J = connectedComponentIn (c '' I ∩ U) x ∧ E0SpearCurves.IsSpearCurve S (coord φ ∘ c) J

/-- `btzrem:curve_spear` (`BTZ_1.tex:913`) with « that meet `Int(S)` », **for a spear**, any `φ`, `M` strongly causal. -/
theorem btzrem_curve_spear_of_stronglyCausal (hM : IsSpacetime C) (hs : C.StronglyCausal) (hR : 0 < R) {φ : U ≃ₜ spear v R} (hφ : IsSingIso φ) :
    RemarkFor C U φ (E0Spear.spear v R) := by
  haveI := hM.t2
  rintro I c hc x ⟨⟨t₀, ht₀, rfl⟩, h₀⟩ hm
  rw [image_component hs hc.1 ht₀ h₀] at hm ⊢
  obtain ⟨_, ⟨t, ht, rfl⟩, hti⟩ := hm
  exact ⟨_, fun s hs => (connectedComponentIn_subset _ _ hs).1, rfl,
    (isSpearCurve_spear_iff hM hR hφ hc.1 ((noEnd_of_inextensible hM hs.isCausal hc).noEndIn U) ht₀ h₀).2 ⟨t, ht, hti⟩⟩

/-- The same, `M` globally hyperbolic. -/
theorem btzrem_curve_spear (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hR : 0 < R) {φ : U ≃ₜ spear v R} (hφ : IsSingIso φ) :
    RemarkFor C U φ (E0Spear.spear v R) :=
  haveI := hM.t2
  btzrem_curve_spear_of_stronglyCausal hM (hG.stronglyCausal (singularFlatAxioms hM).tarentin) hR hφ

/-- `btzrem:curve_spear` with « that meet `Int(S)` », **for a blunt spear** that has no BTZ point of `M`, any `φ`, `M` strongly causal. -/
theorem btzrem_curve_spear_blunt_of_stronglyCausal (hM : IsSpacetime C) (hs : C.StronglyCausal) (h0 : Disjoint U (singType M 0)) (hR : 0 < R)
    {φ : U ≃ₜ bspear v R} (hφ : IsSingIso φ) : RemarkFor C U φ (E0BluntSpear.bspear v R) := by
  haveI := hM.t2
  rintro I c hc x ⟨⟨t₀, ht₀, rfl⟩, h₀⟩ hm
  rw [image_component hs hc.1 ht₀ h₀] at hm ⊢
  obtain ⟨_, ⟨t, ht, rfl⟩, hti⟩ := hm
  exact ⟨_, fun s hs => (connectedComponentIn_subset _ _ hs).1, rfl,
    (isSpearCurve_bspear_iff hM h0 hR hφ hc.1 ((noEnd_of_inextensible hM hs.isCausal hc).noEndIn U) ht₀ h₀).2 ⟨t, ht, hti⟩⟩

/-- The same, `M` globally hyperbolic. -/
theorem btzrem_curve_spear_blunt (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (h0 : Disjoint U (singType M 0)) (hR : 0 < R)
    {φ : U ≃ₜ bspear v R} (hφ : IsSingIso φ) : RemarkFor C U φ (E0BluntSpear.bspear v R) :=
  haveI := hM.t2
  btzrem_curve_spear_blunt_of_stronglyCausal hM (hG.stronglyCausal (singularFlatAxioms hM).tarentin) h0 hR hφ

/-- `U* = reg_{>0}(U)` has no BTZ point. -/
theorem disjoint_inter_regType (hM : IsSpacetime C) (U : Set M) : Disjoint (U ∩ regType M {β | 0 < β}) (singType M 0) := by
  rw [regType_pos_eq hM.isEManifold]
  exact disjoint_left.2 fun x hx h => hx.2 h

/-- **The remark with « that meet `Int(S)` » for the neighbourhoods of l.611 and l.621**: `M` a globally hyperbolic `𝔼_{≥0}`-manifold, and `U` a spear
neighbourhood, with an isomorphism as in the definition; or `U` a blunt spear neighbourhood, and `U* = reg_{>0}(U)`, which is `U` if `M` is an
`𝔼_{>0}`-manifold (`GX.EGeZeroSpears.inter_regType_eq`), as l.621 asks. -/
theorem btzrem_curve_spear_nbhd (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) :
    (∀ (Δ : Set M) (p : M) (R : ℝ) (U : Set M), IsSpearNbhd C Δ p R U → ∃ (v : ℝ) (φ : U ≃ₜ spear v R), IsSingIso φ ∧
      (∃ h : p ∈ U, (φ ⟨p, h⟩ : Mod0) = vertex v) ∧ RemarkFor C U φ (E0Spear.spear v R)) ∧
    ∀ (R : ℝ) (U : Set M), IsBluntSpearNbhd R U → ∃ (v : ℝ) (φ : (U ∩ regType M {β | 0 < β} : Set M) ≃ₜ bspear v R), IsSingIso φ ∧
      RemarkFor C (U ∩ regType M {β | 0 < β}) φ (E0BluntSpear.bspear v R) := by
  refine ⟨fun Δ p R U h => ?_, fun R U h => ?_⟩
  · obtain ⟨v, φ, hφ, hp, -⟩ := h.iso
    exact ⟨v, φ, hφ, hp, btzrem_curve_spear hM hG h.pos hφ⟩
  · obtain ⟨v, φ, hφ⟩ := h.iso
    exact ⟨v, φ, hφ, btzrem_curve_spear_blunt hM hG (disjoint_inter_regType hM U) h.pos hφ⟩

/-- **As printed the remark holds for `U` only if no inextensible causal curve touches `U` along its boundary**: a component whose image does not meet
the interior satisfies the hypotheses over no interval of parameters. -/
theorem isSpearCurve_false_of_disjoint {T : Set Mod0} {S : Set E0} (hM : IsSpacetime C) {φ : U ≃ₜ T} (hφ : IsSingIso φ) (hTS : T = co ⁻¹' S)
    {J : Set ℝ} (hJU : ∀ t ∈ J, c t ∈ U) (hJ : ∀ t ∈ J, c t ∉ interior U) : ¬ E0SpearCurves.IsSpearCurve S (coord φ ∘ c) J := by
  intro h
  obtain ⟨t, ht, h1⟩ := (E0SpearCurves.inextensible_iff_no_end.1 h.inextendible).1.nonempty
  subst hTS
  refine hJ t ht ?_
  rw [interior_eq_pull hM hφ, show interior (co ⁻¹' S : Set Mod0) = co ⁻¹' interior S from (co.preimage_interior S).symm]
  have h2 : coord φ (c t) ∈ interior S := h1
  rw [coord_of_mem φ (hJU t ht)] at h2
  exact ⟨hJU t ht, h2⟩

end Statements

/-! ## 9. An instance, and the remark as printed is false -/

section Instance

/-- A causal curve without end is inextensible. -/
theorem inextensible_of_noEnd {X : Type} [TopologicalSpace X] {C : Causal.Causality X} {c : ℝ → X} {I : Set ℝ} (hc : C.CausalCurveIn ⊤ I c)
    (hE : NoEnd c I) : C.Inextensible ⊤ I c := by
  rw [Causal.Causality.inextensible_iff]
  refine ⟨⟨hc, fun h => ?_⟩, hc, fun h => ?_⟩
  · obtain ⟨q, -, hq⟩ := E0SpearCurves.exists_hasPastEnd_of_pastExtensible hc.nonempty h
    exact (hE q).1 hq
  · have h' : C.dual.PastExtensible ⊤ (-I) (fun t => c (-t)) :=
      Causal.Causality.PastExtensible.of_dual_reverse (C := C.dual) (I := -I) (c := fun t => c (-t)) (by simpa using h)
    obtain ⟨q, -, hq⟩ := E0SpearCurves.exists_hasPastEnd_of_pastExtensible hc.reverse.nonempty h'
    exact (hE q).2 (hasPastEnd_neg hq)

/-- A curve in an open set `W`, causal in `M`, is causal in `W`. -/
theorem causalCurveOn_opens {X : Type u} [TopologicalSpace X] {C : Causal.Causality X} {W : Opens X} {c : ℝ → W} {a b : ℝ}
    (h : C.CausalCurveOn ⊤ (fun t => (c t : X)) a b) : (openCausality C W).CausalCurveOn ⊤ c a b := by
  refine ⟨fun _ _ => trivial, fun t ht N _ htN => ?_⟩
  obtain ⟨l, r, hl, hr, hrel⟩ := h.rel t ht (Causal.imageOpens N) le_top ⟨c t, htN, rfl⟩
  exact ⟨l, r, hl, hr, fun s hs s' hs' h1 h2 h3 => hrel s hs s' hs' h1 h2 h3⟩

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}

/-- The image by a map `f : 𝔼₀ → M`, an a.e. morphism and an open embedding, of the line `t ↦ (t, z)`. -/
theorem causalCurveIn_line (hM : IsSpacetime C) {f : (⊤ : Opens Mod0) → M} (hf : IsAEMorphism 𝐆 𝐗 f) (ho : IsOpenEmbedding f) (z : ℂ) :
    C.CausalCurveIn ⊤ univ (fun t : ℝ => f ⟨co.symm (t, z), trivial⟩) := by
  obtain ⟨e, he, hs, -, h1⟩ := exists_chart_of_map hf ho ⟨vertex 0, trivial⟩
  refine ⟨univ_nonempty, ordConnected_univ, fun a _ b _ => ?_⟩
  refine causalCurveOn_of_charts (ρ := fun t => (t, z)) hM (E0.causalCurveOn_of_curveOn (E0.curveOn_of_continuousOn (W := ⊤) (by fun_prop)
    (fun _ _ => trivial) fun s _ s' _ h => EGeZeroBluntSpear.le_vert z h.le)) fun t _ => ⟨e, he, by rw [hs]; exact ⟨_, rfl⟩, ?_⟩
  refine Eventually.of_forall fun s => ⟨by rw [hs]; exact ⟨_, rfl⟩, ?_⟩
  rw [(h1 _).1]; exact co.apply_symm_apply _

attribute [local instance] sumStructure

/-- **An instance of all the hypotheses, for spears and blunt spears, with a massive particle in the same manifold**, and the two kinds of curves. For
`α > 0`, `α ≠ 2π`, `R > 0`: `N = 𝔼_α ⊔ 𝔼₀`, `N* = reg_{>0}(N)`, both globally hyperbolic; `U` a spear neighbourhood of radius `R` in `N`, `U* = U ∩ N*`
a blunt one in `N*`. The null line `r = R/2`, `θ = 0` of `𝔼₀` is inextensible in `N` and in `N*` and enters the interiors of `U` and `U*`; the null line
`r = R`, `θ = 0` is inextensible in the two, meets `U`, and stays out of the two interiors. -/
theorem exists_instance {α : ℝ} (h0 : 0 < α) (h2 : α ≠ 2 * π) {R : ℝ} (hR : 0 < R) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : SingularGXStructure 𝐆 𝐗 N) (D : Causal.Causality N) (O : Opens N) (Δ : Set N) (p : N) (U : Set N),
      IsSpacetime D ∧ D.GloballyHyperbolic ∧ (singType N α).Nonempty ∧ (O : Set N) = regType N {β | 0 < β} ∧
      IsSpacetime (openCausality D O) ∧ (openCausality D O).GloballyHyperbolic ∧ BTZType.IsEManifold O {β | 0 < β} ∧ (singType O α).Nonempty ∧
      IsSpearNbhd D Δ p R U ∧ IsBluntSpearNbhd R (Subtype.val ⁻¹' U : Set O) ∧
      (∃ c : ℝ → O, D.Inextensible ⊤ univ (fun t => (c t : N)) ∧ (openCausality D O).Inextensible ⊤ univ c ∧
        ∃ t, (c t : N) ∈ interior U ∧ c t ∈ interior (Subtype.val ⁻¹' U : Set O)) ∧
      ∃ c : ℝ → O, D.Inextensible ⊤ univ (fun t => (c t : N)) ∧ (openCausality D O).Inextensible ⊤ univ c ∧ (∃ t, (c t : N) ∈ U) ∧
        ∀ t, (c t : N) ∉ interior U ∧ c t ∉ interior (Subtype.val ⁻¹' U : Set O) := by
  let a : AIdx := some ⟨α, h0⟩
  have ha : a ≠ twoPi := fun h => h2 (congrArg Subtype.val (Option.some_injective _ h))
  let D := E0.sumCausality (modelCausality a) (modelCausality none)
  have hD : IsSpacetime D := isSpacetime_sum (isSpacetime_model a) (isSpacetime_model none)
    (absolutelyMinimal_sum (isSpacetime_model a).4 (isSpacetime_model none).4)
  have hG : D.GloballyHyperbolic := globallyHyperbolic_sum (globallyHyperbolic_model a) (globallyHyperbolic_model none)
  haveI := hD.isEManifold.locallyConnectedSpace
  obtain ⟨x, hx⟩ := exists_mem_sing ha
  have hxα : (Sum.inl x : EAll a ⊕ Mod0) ∈ singType (EAll a ⊕ Mod0) α :=
    mem_singType_image isAEMorphism_inl IsOpenEmbedding.inl ⟨hx, hasType_model a x⟩
  have hinl : ∀ y : EAll a, (Sum.inl y : EAll a ⊕ Mod0) ∉ singType (EAll a ⊕ Mod0) 0 := fun y hy => by
    have h1 : BTZType.HasType α (Sum.inl y : EAll a ⊕ Mod0) := hasType_range (a := a) IsOpenEmbedding.inl isAEMorphism_inl y
    exact h0.ne' (h1.unique hy.1 hy.2)
  let f : (⊤ : Opens Mod0) → EAll a ⊕ Mod0 := fun w => Sum.inr (w : Mod0)
  haveI : LocallyConnectedSpace (⊤ : Opens Mod0) :=
    (⊤ : Opens Mod0).isOpen.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  have hf : IsAEMorphism 𝐆 𝐗 f := IsAEMorphismOf.comp isAEMorphism_inr (isAEMorphism_opensSingular_val (⊤ : Opens Mod0))
  have ho : IsOpenEmbedding f := IsOpenEmbedding.inr.comp (⊤ : Opens Mod0).isOpen.isOpenEmbedding_subtypeVal
  obtain ⟨O, hO⟩ := exists_opens_regType hD
  have hOE := isEManifold_regType hD hO
  obtain ⟨hOG, hOS, -⟩ := btzrem_reg_GH hD hG hO
  have hxO : (Sum.inl x : EAll a ⊕ Mod0) ∈ O := by
    rw [← SetLike.mem_coe, hO, regType_pos_eq hD.isEManifold]; exact hinl x
  have hW : spear 0 R ⊆ (⊤ : Opens Mod0) := fun _ _ => trivial
  set U := img f (spear 0 R) with hU
  -- the lines `(t, r)`, `r > 0`
  have hline : ∀ r : ℝ, 0 < r → ∃ c : ℝ → O, (∀ t, (c t : EAll a ⊕ Mod0) = f ⟨co.symm (t, (r : ℂ)), trivial⟩) ∧
      D.Inextensible ⊤ univ (fun t => (c t : EAll a ⊕ Mod0)) ∧ (openCausality D O).Inextensible ⊤ univ c := by
    intro r hr
    have hmem : ∀ t : ℝ, f ⟨co.symm (t, (r : ℂ)), trivial⟩ ∈ O := fun t => by
      rw [← SetLike.mem_coe, hO, regType_pos_eq hD.isEManifold]
      intro h3
      have h4 : co.symm (t, (r : ℂ)) ∈ Sing 𝐆 𝐗 Mod0 :=
        (Set.ext_iff.1 (isAEMorphism_inr.preimage_reg_sing IsOpenEmbedding.inr.isLocalHomeomorph).2 _).1 h3.1
      have h5 : ((r : ℝ) : ℂ) = 0 := by have h6 := mem_sing_iff0.1 h4; rwa [co.apply_symm_apply] at h6
      exact hr.ne' (by exact_mod_cast h5)
    have hcN : D.CausalCurveIn ⊤ univ (fun t : ℝ => f ⟨co.symm (t, (r : ℂ)), trivial⟩) := causalCurveIn_line hD hf ho _
    have hnear : ∀ q : EAll a ⊕ Mod0, ∃ V ∈ 𝓝 q, ∃ m : ℝ, ∀ t : ℝ, f ⟨co.symm (t, (r : ℂ)), trivial⟩ ∈ V → m - 1 < t ∧ t < m + 1 := by
      rintro (y | y)
      · refine ⟨range Sum.inl, IsOpenEmbedding.inl.isOpen_range.mem_nhds ⟨y, rfl⟩, 0, fun t ht => ?_⟩
        obtain ⟨z, hz⟩ := ht
        cases hz
      · refine ⟨Sum.inr '' {w : Mod0 | (co y).1 - 1 < (co w).1 ∧ (co w).1 < (co y).1 + 1}, ?_, (co y).1, fun t ht => ?_⟩
        · refine IsOpenEmbedding.inr.isOpenMap.image_mem_nhds (IsOpen.mem_nhds ?_ ⟨by linarith, by linarith⟩)
          exact (isOpen_lt continuous_const (continuous_fst.comp co.continuous)).inter (isOpen_lt (continuous_fst.comp co.continuous) continuous_const)
        · obtain ⟨w, hw, hwt⟩ := ht
          obtain rfl : w = co.symm (t, (r : ℂ)) := Sum.inr_injective hwt
          have h6 : (co (co.symm (t, (r : ℂ)))).1 = t := by rw [co.apply_symm_apply]
          rw [mem_setOf_eq, h6] at hw
          exact hw
    have hNE : NoEnd (fun t : ℝ => f ⟨co.symm (t, (r : ℂ)), trivial⟩) univ := fun q => by
      obtain ⟨V, hV, m, hm⟩ := hnear q
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨t₀, -, h'⟩ := h V hV
        have := (hm _ (h' (min t₀ (m - 2)) trivial (min_le_left _ _))).1
        linarith [min_le_right t₀ (m - 2)]
      · obtain ⟨t₀, -, h'⟩ := h V hV
        have := (hm _ (h' (max t₀ (m + 2)) trivial (le_max_left _ _))).2
        linarith [le_max_right t₀ (m + 2)]
    refine ⟨fun t => ⟨_, hmem t⟩, fun t => rfl, inextensible_of_noEnd hcN hNE, inextensible_of_noEnd
      ⟨univ_nonempty, ordConnected_univ, fun s _ t _ => causalCurveOn_opens (hcN.curve s trivial t trivial)⟩ fun q => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact (hNE q).1 fun V hV => h _ (continuous_subtype_val.continuousAt.preimage_mem_nhds hV)
    · exact (hNE q).2 fun V hV => h _ (continuous_subtype_val.continuousAt.preimage_mem_nhds hV)
  have hintU : interior U = img f (interior (spear 0 R)) := interior_img ho _
  have hintO : interior (Subtype.val ⁻¹' U : Set O) = Subtype.val ⁻¹' interior U :=
    (O.isOpen.isOpenEmbedding_subtypeVal.isOpenMap.preimage_interior_eq_interior_preimage continuous_subtype_val U).symm
  have himg : ∀ (A : Set Mod0) (t r : ℝ), f ⟨co.symm (t, (r : ℂ)), trivial⟩ ∈ img f A ↔ co.symm (t, (r : ℂ)) ∈ A := fun A t r => by
    constructor
    · rintro ⟨w, hw, e⟩; rw [ho.injective e] at hw; exact hw
    · exact fun h => ⟨_, h, rfl⟩
  have hrad : ∀ t r : ℝ, 0 < r → E0.rad (co (co.symm (t, (r : ℂ)))) = r := fun t r hr => by
    rw [co.apply_symm_apply]; simp [E0.rad, abs_of_pos hr]
  have hfst : ∀ t r : ℝ, (co (co.symm (t, (r : ℂ)))).1 = t := fun t r => by rw [co.apply_symm_apply]
  refine ⟨EAll a ⊕ Mod0, _, _, D, O, _, _, U, hD, hG, ⟨_, hxα⟩, hO, hOS, hOG, hOE, ?_, isSpearNbhd_of_chart hD hG hf ho hR hW,
    isBluntSpearNbhd_regType hD hf ho hR hW hO, ?_, ?_⟩
  · have h1 : (⟨Sum.inl x, hxO⟩ : O) ∈ Sing 𝐆 𝐗 O := by rw [sing_opensSingular]; exact hxα.1
    obtain ⟨β, -, hβ⟩ := hOE _ h1
    have h3 := mem_singType_image (isAEMorphism_opensSingular_val O) O.isOpen.isOpenEmbedding_subtypeVal ⟨h1, hβ⟩
    obtain rfl := h3.2.unique h3.1 hxα.2
    exact ⟨_, h1, hβ⟩
  · obtain ⟨c, hcf, h3, h4⟩ := hline (R / 2) (by linarith)
    have h5 : (c R : EAll a ⊕ Mod0) ∈ interior U := by
      rw [hintU, hcf, himg, interior_spear hR, mem_setOf_eq, hrad _ _ (by linarith), hfst]
      constructor <;> linarith
    exact ⟨c, h3, h4, R, h5, by rw [hintO]; exact h5⟩
  · obtain ⟨c, hcf, h3, h4⟩ := hline R hR
    have h5 : ∀ t, (c t : EAll a ⊕ Mod0) ∉ interior U := fun t h => by
      rw [hintU, hcf, himg, interior_spear hR, mem_setOf_eq, hrad _ _ hR] at h
      exact lt_irrefl _ h.2
    refine ⟨c, h3, h4, ⟨R, ?_⟩, fun t => ⟨h5 t, by rw [hintO]; exact h5 t⟩⟩
    rw [hcf, himg, mem_spear, hrad _ _ hR, hfst]
    constructor <;> linarith

/-- **The remark of l.913 is false as printed, for spears and for blunt spears; it is true with « that meet `Int(S)` »**: in the manifolds `N` and `N*` of
`exists_instance`, for every singular isomorphism `φ` of the neighbourhood. -/
theorem exists_printed_false {α : ℝ} (h0 : 0 < α) (h2 : α ≠ 2 * π) {R : ℝ} (hR : 0 < R) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : SingularGXStructure 𝐆 𝐗 N) (D : Causal.Causality N) (O : Opens N) (Δ : Set N) (p : N) (U : Set N),
      IsSpacetime D ∧ D.GloballyHyperbolic ∧ (singType N α).Nonempty ∧ IsSpacetime (openCausality D O) ∧ (openCausality D O).GloballyHyperbolic ∧
      BTZType.IsEManifold O {β | 0 < β} ∧ IsSpearNbhd D Δ p R U ∧ IsBluntSpearNbhd R (Subtype.val ⁻¹' U : Set O) ∧
      (∀ (v : ℝ) (φ : U ≃ₜ spear v R), IsSingIso φ → RemarkFor D U φ (E0Spear.spear v R) ∧ ¬ PrintedFor D U φ (E0Spear.spear v R)) ∧
      ∀ (v : ℝ) (φ : (Subtype.val ⁻¹' U : Set O) ≃ₜ bspear v R), IsSingIso φ →
        RemarkFor (openCausality D O) _ φ (E0BluntSpear.bspear v R) ∧ ¬ PrintedFor (openCausality D O) _ φ (E0BluntSpear.bspear v R) := by
  obtain ⟨N, _, _, D, O, Δ, p, U, hD, hG, hα, hO, hOS, hOG, hOE, -, hU, hU', -, c, h3, h4, ⟨t, ht⟩, h5⟩ := exists_instance h0 h2 hR
  refine ⟨N, _, _, D, O, Δ, p, U, hD, hG, hα, hOS, hOG, hOE, hU, hU', fun v φ hφ => ⟨btzrem_curve_spear hD hG hR hφ, fun h => ?_⟩,
    fun v φ hφ => ⟨btzrem_curve_spear_blunt hOS hOG (by rw [singType_zero_eq_empty hOS hOE]; exact disjoint_empty _) hR hφ, fun h => ?_⟩⟩
  · obtain ⟨J, -, hJ, hc⟩ := h univ _ h3 _ ⟨⟨t, trivial, rfl⟩, ht⟩
    refine isSpearCurve_false_of_disjoint hD hφ rfl (fun s hs => ?_) (fun s _ => (h5 s).1) hc
    have h6 : (c s : N) ∈ (fun t => (c t : N)) '' J := ⟨s, hs, rfl⟩
    rw [hJ] at h6
    exact (connectedComponentIn_subset _ _ h6).2
  · obtain ⟨J, -, hJ, hc⟩ := h univ _ h4 (c t) ⟨⟨t, trivial, rfl⟩, ht⟩
    refine isSpearCurve_false_of_disjoint hOS hφ (bspear_eq_preimage v R) (fun s hs => ?_) (fun s _ => (h5 s).2) hc
    have h6 : c s ∈ c '' J := ⟨s, hs, rfl⟩
    rw [hJ] at h6
    exact (connectedComponentIn_subset _ _ h6).2

/-- **The remark of l.913 is false as printed in `𝔼₀` itself**, connected and globally hyperbolic: for a spear neighbourhood of each radius `R > 0` and
every singular isomorphism `φ` of it. The curve is the null line `r = R`, `θ = 0`. -/
theorem exists_printed_false_e0 {R : ℝ} (hR : 0 < R) : ∃ (Δ : Set Mod0) (p : Mod0) (U : Set Mod0), IsSpacetime (modelCausality none) ∧
    (modelCausality none).GloballyHyperbolic ∧ ConnectedSpace Mod0 ∧ IsSpearNbhd (modelCausality none) Δ p R U ∧
    ∀ (v : ℝ) (φ : U ≃ₜ spear v R), IsSingIso φ → ¬ PrintedFor (modelCausality none) U φ (E0Spear.spear v R) := by
  have hD := isSpacetime_model none
  have hG := globallyHyperbolic_model none
  haveI := hD.isEManifold.locallyConnectedSpace
  haveI : LocallyConnectedSpace (⊤ : Opens Mod0) := (⊤ : Opens Mod0).isOpen.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  let f : (⊤ : Opens Mod0) → Mod0 := Subtype.val
  have hf : IsAEMorphism 𝐆 𝐗 f := isAEMorphism_opensSingular_val (⊤ : Opens Mod0)
  have ho : IsOpenEmbedding f := (⊤ : Opens Mod0).isOpen.isOpenEmbedding_subtypeVal
  have hW : spear 0 R ⊆ (⊤ : Opens Mod0) := fun _ _ => trivial
  refine ⟨_, _, img f (spear 0 R), hD, hG, ?_, isSpearNbhd_of_chart hD hG hf ho hR hW, fun v φ hφ h => ?_⟩
  · exact co.symm.surjective.connectedSpace co.symm.continuous
  have hcN : (modelCausality none).CausalCurveIn ⊤ univ (fun t : ℝ => co.symm (t, (R : ℂ))) := causalCurveIn_line hD hf ho _
  have hNE : NoEnd (fun t : ℝ => co.symm (t, (R : ℂ))) univ := fun q => by
    have hV : {w : Mod0 | (co q).1 - 1 < (co w).1 ∧ (co w).1 < (co q).1 + 1} ∈ 𝓝 q :=
      ((isOpen_lt continuous_const (continuous_fst.comp co.continuous)).inter
        (isOpen_lt (continuous_fst.comp co.continuous) continuous_const)).mem_nhds ⟨sub_one_lt (co q).1, lt_add_one (co q).1⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨t₀, -, h'⟩ := h _ hV
      have := (h' (min t₀ ((co q).1 - 2)) trivial (min_le_left _ _)).1
      rw [co.apply_symm_apply] at this
      linarith [min_le_right t₀ ((co q).1 - 2)]
    · obtain ⟨t₀, -, h'⟩ := h _ hV
      have := (h' (max t₀ ((co q).1 + 2)) trivial (le_max_left _ _)).2
      rw [co.apply_symm_apply] at this
      linarith [le_max_right t₀ ((co q).1 + 2)]
  have hU : ∀ w, w ∈ img f (spear 0 R) ↔ w ∈ spear 0 R := fun w => ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun h => ⟨⟨w, trivial⟩, h, rfl⟩⟩
  have hr : E0.rad ((R, (R : ℂ)) : E0) = R := by simp [E0.rad, abs_of_pos hR]
  have hm : co.symm (R, (R : ℂ)) ∈ img f (spear 0 R) := by
    rw [hU, mem_spear, co.apply_symm_apply, hr]
    exact ⟨by show R ≤ 2 * (R - 0); linarith, le_rfl⟩
  have hn : ∀ t : ℝ, co.symm (t, (R : ℂ)) ∉ interior (img f (spear 0 R)) := fun t ht => by
    rw [interior_img ho] at ht
    obtain ⟨x, hx, hxe⟩ := ht
    have hx' : (x : Mod0) ∈ interior (spear 0 R) := hx
    rw [show (x : Mod0) = co.symm (t, (R : ℂ)) from hxe, interior_spear hR, mem_setOf_eq, co.apply_symm_apply] at hx'
    exact absurd hx'.2 (by simp [E0.rad, abs_of_pos hR])
  obtain ⟨J, -, hJ, hc⟩ := h univ _ (inextensible_of_noEnd hcN hNE) _ ⟨⟨R, trivial, rfl⟩, hm⟩
  refine isSpearCurve_false_of_disjoint hD hφ rfl (fun s hs => ?_) (fun s _ => hn s) hc
  have h6 : co.symm (s, (R : ℂ)) ∈ (fun t : ℝ => co.symm (t, (R : ℂ))) '' J := ⟨s, hs, rfl⟩
  rw [hJ] at h6
  exact (connectedComponentIn_subset _ _ h6).2

end Instance

end EGeZeroCurveSpear
end GX
