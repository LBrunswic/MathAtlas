import Causal.Cone.Count.Step
import Causal.Cone.Enlarge.Sequence
import Causal.Cone.Step.FutureSet
import Causal.Cone.Time.Proper
import Causal.Dominating

/-!
# From hypersurfaces to order: uniqueness across hypersurfaces gives a dominating causality

Target `T-loc-dominating-bridge` (`programme/roadmap.toml`, DEC-386). **No label is marked**: no label of `ETT.tex`. The
statements are those of the lecture notes, `lectures/ett/16-dominating.tex`, section « From hypersurfaces to order »; their labels are
given between brackets.

> Let $C$ be a closed cone field on $M$ with no empty fibre, and $\Omega\subset C$ an open cone field, which may be empty. If
> $u\in\mathrm{Sol}(M)$ is unique across the hypersurfaces of $C$, the causality of $\Omega\subset C$ dominates the equation at $u$.
> (`thm:bridge`)

* `UniqueAcrossUp C 𝓔 u`, `UniqueAcrossDown C 𝓔 u`: the assertions (1) and (2) of `def:unique-across`; `UniqueAcross` is both.
* **`UniqueAcross.dominates`** [`thm:bridge`]: the causality of every cone pair whose closed field is `C` dominates the equation at `u`.
  `UniqueAcross.determined` is the same, unfolded: `u` is determined by the past and by the future.
* `UniqueAcrossUp.determinedByPast`, `UniqueAcrossDown.determinedByFuture`: each half needs one assertion only.
* `UniqueAcrossUp.reverse`: time reversal takes assertion (1) for `C` to assertion (2) for the opposite cones.
* `OpenConeField.over`, `ClosedConeField.over`: a cone field over an open, or a closed, set, and empty elsewhere.

## The proof

That of the text, in the direction of the future; the past comes by time reversal. `U = {δ ‖y - p‖ + |l y| < ρ}` in the chart at `p`. The step
function `F` is that of `Causal.IsFutureSet.exists_step`, on the whole of `M`, for the future `A` of `p` in `U` for an enlargement `Ω n`: it
is a future set of the open field `Ω n` over `U`, and the closed field is `C` over the compact set `K = {l ≤ s, q ≤ ρ/2}` of `U`. So the
step lemma is not needed on the open submanifold `U`. `F = 1` at `p`, which is in the closure of `A`: no point `p_n` is needed. The foot (step 2 of
the text) is `StepChart.coneLe_of_mem_closure`. The first bad point is a maximum of `l / 4s + F` on the bad points of `K`.

## Hypothesis checklist

| the text | here |
|---|---|
| `M` of class `C^∞`, Hausdorff, with a countable basis | ✓ carried (σ-compact, of finite dimension) |
| `C` a closed cone field, each fibre in an open half space | ✓ carried: `ClosedConeField` and `hreg`, as the library's fields may have a full fibre |
| — no empty fibre | ⚠ weakened: not used. Where the fibre is empty, `UniqueAcross` with `φ` constant gives the conclusion |
| — no continuity beyond « closed » | ✓ nothing more is asked |
| `Ω ⊆ C` open, perhaps empty | ✓ any `P : ConePair E M`, with `C = P.causal` |
| `u ∈ Sol(M)` | ⚠ weakened: not used, `u` is a map |
| `φ : V → ℝ` of class `C^∞` | ✓ `φ : M → ℝ` with `ContMDiffOn … ∞ φ V`: the values off `V` play no role |
| `dφ_p > 0` on `C(p)`, at the point `p` only | ✓ `IncAt C φ p` |

## SCOPE (disclosed)

* « Dominates the equation at `u` » is `Causality.Dominates` (`Causal.Dominating`), the conjunction of `DeterminedByPast` and
  `DeterminedByFuture`.
* A full fibre cannot be allowed at `p`: there `dφ_p > 0` on `C(p)` is impossible, and `UniqueAcross` says nothing.
* An instance where all the hypotheses hold is in `Causal.Model.DominatingBridge`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M]

/-! ### A cone field over a set -/

section Over

variable [IsManifold 𝓘(ℝ, E) 1 M]

/-- The vectors of an open cone field over an open set `U`; no vector elsewhere. -/
def OpenConeField.over (Ω : OpenConeField E M) (U : Opens M) : OpenConeField E M where
  carrier := Ω.carrier ∩ {p | p.1 ∈ U}
  isCone x := ⟨fun _ _ hk hv ↦ ⟨(Ω.isCone x).smul hk hv.1, hv.2⟩, fun _ _ hv hw ↦ ⟨(Ω.isCone x).add hv.1 hw.1, hv.2⟩⟩
  isOpen := Ω.isOpen.inter (U.isOpen.preimage (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E))))

/-- The timelike relation in `U` is that of the cones over `U`. -/
theorem OpenConeField.coneLt_over_iff {Ω : OpenConeField E M} {U : Opens M} {x y : M} :
    ConeLt (Ω.over U).carrier univ x y ↔ ConeLt Ω.carrier (U : Set M) x y := by
  constructor <;> refine Relation.TransGen.mono ?_
  · rintro _ _ ⟨γ, a, b, h, h1, h2⟩
    exact ⟨γ, a, b, ⟨h.lt, fun t ht ↦ (h.vel_mem t ht).2, h.contMDiffAt, fun t ht ↦ (h.vel_mem t ht).1⟩, h1, h2⟩
  · rintro _ _ ⟨γ, a, b, h, h1, h2⟩
    exact ⟨γ, a, b, ⟨h.lt, fun _ _ ↦ trivial, h.contMDiffAt, fun t ht ↦ ⟨h.vel_mem t ht, h.mem t ht⟩⟩, h1, h2⟩

/-- The vectors of a closed cone field over a closed set `K`; no vector elsewhere. -/
def ClosedConeField.over (C : ClosedConeField E M) {K : Set M} (hK : IsClosed K) : ClosedConeField E M where
  carrier := C.carrier ∩ {p | p.1 ∈ K}
  isCone x := ⟨fun _ _ hk hv ↦ ⟨(C.isCone x).smul hk hv.1, hv.2⟩, fun _ _ hv hw ↦ ⟨(C.isCone x).add hv.1 hw.1, hv.2⟩⟩
  full_or_regular x := by
    by_cases hx : x ∈ K
    · refine (C.full_or_regular x).imp (fun h ↦ eq_univ_of_forall fun v ↦ ⟨eq_univ_iff_forall.1 h v, hx⟩) fun h ↦
        h.mono fun v hv ↦ hv.1
    · exact Or.inr (isRegularCone_empty.mono fun v hv ↦ hx hv.2)
  isClosed := by
    rw [inter_union_distrib_right]
    exact C.isClosed.inter ((hK.preimage (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E)))).union isClosed_zeroVec)

end Over

/-! ### Unique across the hypersurfaces -/

variable [IsManifold 𝓘(ℝ, E) 1 M] {B : Type w}

/-- **Unique across the hypersurfaces of `C`, upwards** (`def:unique-across`, (1)): on an open `V`, let `φ` be of class `C^∞` with
`dφ_p > 0` on `C(p)`; a solution `v` on `V` which is `u` where `φ < φ(p)` is `u` near `p`. -/
def UniqueAcrossUp (C : ClosedConeField E M) (𝓔 : Equation M B) (u : M → B) : Prop :=
  ∀ (V : Opens M) (p : M), p ∈ V → ∀ v ∈ 𝓔.Sol V, ∀ φ : M → ℝ, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ φ V → IncAt C φ p →
    (∀ z : V, φ z < φ p → v z = u z) → ∀ᶠ z in 𝓝 p, ∀ hz : z ∈ V, v ⟨z, hz⟩ = u z

/-- **Unique across the hypersurfaces of `C`, downwards** (`def:unique-across`, (2)): the same with `φ > φ(p)`. -/
def UniqueAcrossDown (C : ClosedConeField E M) (𝓔 : Equation M B) (u : M → B) : Prop :=
  ∀ (V : Opens M) (p : M), p ∈ V → ∀ v ∈ 𝓔.Sol V, ∀ φ : M → ℝ, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ φ V → IncAt C φ p →
    (∀ z : V, φ p < φ z → v z = u z) → ∀ᶠ z in 𝓝 p, ∀ hz : z ∈ V, v ⟨z, hz⟩ = u z

/-- **`u` is unique across the hypersurfaces of `C`** (`def:unique-across`). -/
def UniqueAcross (C : ClosedConeField E M) (𝓔 : Equation M B) (u : M → B) : Prop :=
  UniqueAcrossUp C 𝓔 u ∧ UniqueAcrossDown C 𝓔 u

variable {C : ClosedConeField E M} {𝓔 : Equation M B} {u : M → B}

/-- Time reversal, `φ ↦ -φ`: one assertion for `C` is the other one for the opposite cones. -/
theorem UniqueAcrossUp.reverse (h : UniqueAcrossUp C 𝓔 u) : UniqueAcrossDown C.reverse 𝓔 u := by
  intro V p hp v hv φ hφ hinc hvu
  have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ p :=
    (hφ.contMDiffAt (V.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)
  exact h V p hp v hv (fun z ↦ -φ z) hφ.neg ((incAt_reverse_iff hd).1 hinc) fun z hz ↦ hvu z (neg_lt_neg_iff.1 hz)

/-! ### The future -/

/-- The derivative of a linear form of the chart at `y`. -/
theorem dAt_form {y b : M} (hb : b ∈ (chartAt E y).source) (l : E →L[ℝ] ℝ) (c k : ℝ) {v : TangentSpace 𝓘(ℝ, E) b} {w : E}
    (hw : chartVec y (chartAt E y b, w) = (⟨b, v⟩ : TangentBundle 𝓘(ℝ, E) M)) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun z ↦ k * (l (chartAt E y z) - c)) b ∧
      dAt (fun z ↦ k * (l (chartAt E y z) - c)) ⟨b, v⟩ = k * l w := by
  set e := chartAt E y with he
  have hg : ContDiff ℝ 1 fun q : E ↦ k * (l q - c) := by fun_prop
  have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun z ↦ k * (l (e z) - c)) b :=
    ((contMDiffAt_iff_contDiffAt.2 hg.contDiffAt).comp b (contMDiffAt_chart hb)).mdifferentiableAt one_ne_zero
  refine ⟨hd, ?_⟩
  have hq := e.map_source hb
  rw [← hw, dAt_chartVec hq (by rwa [← he, e.left_inv hb])]
  have h1 : (fun z ↦ k * (l (e z) - c)) ∘ e.symm =ᶠ[𝓝 (e b)] fun q ↦ k * (l q - c) := by
    filter_upwards [e.open_target.mem_nhds hq] with q hq
    simp only [Function.comp_apply, e.right_inv hq]
  rw [h1.fderiv_eq, ((l.hasFDerivAt.sub_const c).const_mul k).fderiv]
  simp

variable [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E] [T2Space M]

/-- **`thm:bridge`, the future half**: if `u` is unique across the hypersurfaces of the closed cone field, downwards, it is determined by
the future. No fibre is asked to be non-empty. -/
theorem UniqueAcrossDown.determinedByFuture [SigmaCompactSpace M] {P : ConePair E M}
    (hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x)) (h : UniqueAcrossDown P.causal 𝓔 u) :
    P.causality.DeterminedByFuture 𝓔 u := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  intro x₀ N hN
  -- a point with an empty fibre
  rcases (coneAt P.causal.carrier x₀).eq_empty_or_nonempty with hemp | hne
  · refine ⟨⟨interior N, isOpen_interior⟩, mem_interior_iff_mem_nhds.2 hN, interior_subset, fun v hv _ ↦ ?_⟩
    refine h _ x₀ (mem_interior_iff_mem_nhds.2 hN) v hv (fun _ ↦ 0) contMDiffOn_const (fun w hw ↦ ?_)
      fun z hz ↦ absurd hz (lt_irrefl _)
    rw [hemp] at hw; exact hw.elim
  -- the enlargements, and the form at `x₀`
  obtain ⟨Ω, hΩ, -, hΩreg⟩ := P.causal.exists_isEnlarging (.full E M) (subset_univ _)
  set D : ℕ → ClosedConeField E M := fun n ↦ .hull (Ω n).carrier with hD
  set e := chartAt E x₀ with he
  set q₀ := e x₀ with hq₀'
  have hx₀ : x₀ ∈ e.source := mem_chart_source E x₀
  have hq₀ : q₀ ∈ e.target := e.map_source hx₀
  obtain ⟨l, hl⟩ : ∃ l : E →L[ℝ] ℝ, ∀ w ∈ (D 0).inChart x₀ q₀, 0 < l w := by
    obtain ⟨p', hp'⟩ : IsRegularCone (coneAt (D 0).carrier (e.symm q₀)) := hΩreg hreg 0 _
    exact ⟨p'.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm q₀), fun v hv ↦ hp' _ hv⟩
  obtain ⟨δ, hδ, hev⟩ := (D 0).exists_norm_le_form hq₀ hl
  have hN' : e.symm ⁻¹' N ∈ 𝓝 q₀ := (e.continuousAt_symm hq₀).preimage_mem_nhds (by rwa [e.left_inv hx₀])
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hev (inter_mem (e.open_target.mem_nhds hq₀) hN'))
  let σ : StepChart E M := ⟨x₀, l, δ, R / 2, hδ, half_pos hR, fun q hq ↦ (hball (by
    rwa [show 2 * (R / 2) = R by ring] at hq)).2.1⟩
  have hbig : ∀ {x}, x ∈ σ.big ↔ x ∈ e.source ∧ e x ∈ Metric.closedBall q₀ R := fun {x} ↦ by
    change (x ∈ e.source ∧ e x ∈ Metric.closedBall q₀ (2 * (R / 2))) ↔ _
    rw [show 2 * (R / 2) = R by ring]
  have hσ : ∀ n, σ.Bounds (D n) σ.big := fun n x hx w hw ↦
    (hball (hbig.1 hx.2).2).1 w (union_subset_union_left _ (hΩ.hull_antitone (Nat.zero_le n)) hw)
  have hCform : ∀ x ∈ σ.big, ∀ w, chartVec x₀ (e x, w) ∈ P.causal.withZero → δ * ‖w‖ ≤ l w := fun x hx w hw ↦
    hσ 0 x ⟨hx, hx⟩ w (union_subset_union_left _ (hΩ.subset_hull 0) hw)
  -- the clock `Λ` and the function `Q`; the open set `U`
  set Λ : M → ℝ := fun x ↦ l (e x) - l q₀ with hΛ
  set Q : M → ℝ := fun x ↦ δ * ‖e x - q₀‖ + |Λ x| with hQ
  have hΛ0 : Λ x₀ = 0 := sub_self _
  have hQ0 : Q x₀ = 0 := by simp only [hQ, hΛ0]; simp [← hq₀']
  have hΛQ : ∀ x, |Λ x| ≤ Q x := fun x ↦ le_add_of_nonneg_left (mul_nonneg hδ.le (norm_nonneg _))
  have hΛc : ContinuousOn Λ e.source := (l.continuous.comp_continuousOn e.continuousOn).sub continuousOn_const
  have hQc : ContinuousOn Q e.source :=
    (continuousOn_const.mul (e.continuousOn.sub continuousOn_const).norm).add hΛc.abs
  set ρ : ℝ := δ * R with hρ
  have hρ0 : 0 < ρ := mul_pos hδ hR
  have hQbig : ∀ x ∈ e.source, Q x < ρ → x ∈ σ.big := fun x hx hxQ ↦ by
    refine hbig.2 ⟨hx, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_contra hc
    have h1 := mul_lt_mul_of_pos_left (not_le.1 hc) hδ
    have h2 := abs_nonneg (Λ x)
    simp only [hQ] at hxQ
    linarith
  set U : Opens M := ⟨e.source ∩ Q ⁻¹' Iio ρ, hQc.isOpen_inter_preimage e.open_source isOpen_Iio⟩ with hU
  have hUbig : (U : Set M) ⊆ σ.big := fun x hx ↦ hQbig x hx.1 hx.2
  have hx₀U : x₀ ∈ U := ⟨hx₀, by rw [mem_preimage, hQ0]; exact hρ0⟩
  refine ⟨U, hx₀U, fun x hx ↦ ?_, fun v hv hfut ↦ ?_⟩
  · have := (hball (hbig.1 (hUbig hx)).2).2.2
    rwa [mem_preimage, e.left_inv hx.1] at this
  -- the good points
  set G : Set M := {y | ∀ᶠ z in 𝓝 y, ∀ hz : z ∈ U, v ⟨z, hz⟩ = u z} with hG
  have hGo : IsOpen G := isOpen_setOf_eventually_nhds
  by_contra hbad
  have hbad : x₀ ∉ G := hbad
  -- the compact set `K`, and the foot `Z`
  set s : ℝ := ρ / 8 with hs
  have hs0 : 0 < s := by positivity
  have hbigs : σ.big ⊆ e.source := fun x hx ↦ hx.1
  have hbigc : IsClosed σ.big := σ.isCompact_big.isClosed
  set K : Set M := σ.big ∩ {x | Λ x ≤ s ∧ Q x ≤ ρ / 2} with hK
  have hKcl : IsClosed K := by
    have h1 := (hΛc.mono hbigs).preimage_isClosed_of_isClosed hbigc (isClosed_Iic (a := s))
    have h2 := (hQc.mono hbigs).preimage_isClosed_of_isClosed hbigc (isClosed_Iic (a := ρ / 2))
    have h3 : K = (σ.big ∩ Λ ⁻¹' Iic s) ∩ (σ.big ∩ Q ⁻¹' Iic (ρ / 2)) := by
      ext x
      exact ⟨fun hx ↦ ⟨⟨hx.1, hx.2.1⟩, hx.1, hx.2.2⟩, fun hx ↦ ⟨hx.1.1, hx.1.2, hx.2.2⟩⟩
    rw [h3]; exact h1.inter h2
  have hKc : IsCompact K := σ.isCompact_big.of_isClosed_subset hKcl inter_subset_left
  have hKU : K ⊆ U := fun x hx ↦ ⟨hx.1.1, lt_of_le_of_lt hx.2.2 (by linarith)⟩
  have hx₀K : x₀ ∈ K := ⟨hUbig hx₀U, by rw [hΛ0]; exact hs0.le, by rw [hQ0]; positivity⟩
  set Z : Set M := (K ∩ Gᶜ) \ {x | x ∈ e.source ∧ Λ x < s ∧ Q x < ρ / 2} with hZ
  have hWo : IsOpen {x | x ∈ e.source ∧ Λ x < s ∧ Q x < ρ / 2} := by
    have h1 := (hΛc.isOpen_inter_preimage e.open_source (isOpen_Iio (a := s))).inter
      (hQc.isOpen_inter_preimage e.open_source (isOpen_Iio (a := ρ / 2)))
    have h2 : {x | x ∈ e.source ∧ Λ x < s ∧ Q x < ρ / 2} = (e.source ∩ Λ ⁻¹' Iio s) ∩ (e.source ∩ Q ⁻¹' Iio (ρ / 2)) := by
      ext x
      exact ⟨fun hx ↦ ⟨⟨hx.1, hx.2.1⟩, hx.1, hx.2.2⟩, fun hx ↦ ⟨hx.1.1, hx.1.2, hx.2.2⟩⟩
    rw [h2]; exact h1
  have hZcl : IsClosed Z := (hKcl.inter hGo.isClosed_compl).sdiff hWo
  -- the futures of `x₀` in `U` for the enlargements
  set A : ℕ → Set M := fun n ↦ {y | ConeLt ((Ω n).over U).carrier univ x₀ y} with hA
  have hAle : ∀ n, ∀ y ∈ A n, ConeLe (D n).withZero σ.big x₀ y := fun n y hy ↦
    (OpenConeField.coneLt_over_iff.1 hy).coneLe.mono ((ClosedConeField.subset_hull _).trans subset_union_left) hUbig
  have hAanti : ∀ m n, m ≤ n → A n ⊆ A m := fun m n hmn y hy ↦
    ConeLt.mono hy (inter_subset_inter_left _ (hΩ.antitone hmn)) Subset.rfl
  -- a limit of points of the futures is after `x₀`
  have hlim : ∀ a, (∀ n, a ∈ closure (A n)) → Λ a ≤ s → P.causality.le U x₀ a := by
    intro a ha has
    have h1 : ConeLe P.causal.withZero (σ.big ∩ σ.big) x₀ a := by
      refine σ.coneLe_of_mem_closure (D := D) (fun m n hmn ↦ hΩ.hull_antitone hmn) hΩ.iInter_hull.subset σ.isCompact_big hσ
        fun n ↦ ?_
      have hc : Continuous fun y : M ↦ (x₀, y) := by fun_prop
      refine closure_mono ?_ (image_closure_subset_closure_image hc (mem_image_of_mem _ (ha n)))
      rintro _ ⟨y, hy, rfl⟩
      rw [inter_self]
      exact hAle n y hy
    rw [inter_self] at h1
    obtain ⟨γ, c, d, hγ, hc, hd⟩ := h1
    have hest : ∀ t ∈ Icc c d, ∀ t' ∈ Icc c d, t ≤ t' → δ * ‖e (γ t') - e (γ t)‖ ≤ Λ (γ t') - Λ (γ t) :=
      fun t ht t' ht' htt' ↦ by
        have := hγ.norm_sub_le_form hδ.le (y := x₀) (p := l) (fun t ht ↦ (hγ.mem t ht).1)
          (fun t ht ↦ hCform _ (hγ.mem t ht)) ht ht' htt'
        rw [map_sub] at this
        simp only [hΛ]; linarith
    have hIc : c ∈ Icc c d := ⟨le_rfl, hγ.le⟩
    have hId : d ∈ Icc c d := ⟨hγ.le, le_rfl⟩
    refine ⟨γ, c, d, hγ.subarc le_rfl hγ.le le_rfl fun t ht ↦ ⟨(hγ.mem t ht).1, ?_⟩, hc, hd⟩
    have h2 := hest c hIc t ht ht.1
    have h3 := hest t ht d hId ht.2
    rw [hc, hΛ0] at h2
    rw [hd] at h3
    have h4 := mul_nonneg hδ.le (norm_nonneg (e (γ t) - q₀))
    have h5 := mul_nonneg hδ.le (norm_nonneg (e a - e (γ t)))
    have h6 : |Λ (γ t)| = Λ (γ t) := abs_of_nonneg (by linarith)
    change δ * ‖e (γ t) - q₀‖ + |Λ (γ t)| < ρ
    rw [h6]; linarith
  -- the foot: for some `n`, no bad point of the foot is in the closure of `A n`
  obtain ⟨n, hn⟩ : ∃ n, closure (A n) ∩ Z = ∅ := by
    by_contra hcon
    push Not at hcon
    have hZc : IsCompact Z := hKc.of_isClosed_subset hZcl (sdiff_subset.trans inter_subset_left)
    obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n ↦ closure (A n) ∩ Z)
      (fun n ↦ inter_subset_inter_left _ (closure_mono (hAanti n (n + 1) n.le_succ))) hcon
      (hZc.inter_left isClosed_closure) fun n ↦ isClosed_closure.inter hZcl
    have ha' := mem_iInter.1 ha
    have haZ : a ∈ Z := (ha' 0).2
    refine haZ.1.2 (hfut a (hlim a (fun n ↦ (ha' n).1) haZ.1.1.2.1) fun hax ↦ haZ.2 ?_)
    rw [hax]
    exact ⟨hx₀, by rw [hΛ0]; exact hs0, by rw [hQ0]; positivity⟩
  have hAZ : closure (A n) ⊆ Zᶜ := fun y hy hyZ ↦ (hn.subset ⟨hy, hyZ⟩ : y ∈ (∅ : Set M))
  -- `x₀` is in the closure of its future
  have hx₀A : x₀ ∈ closure (A n) := by
    refine mem_closure_iff_nhds.2 fun O hO ↦ ?_
    obtain ⟨-, -, b, hb, -, h2⟩ := ConePair.exists_lt_lt (P := .ofOpen (Ω n)) (x := x₀) (hne.mono fun w hw ↦ hΩ.subset n hw)
      hx₀U hO
    exact ⟨b, hb, OpenConeField.coneLt_over_iff.2 h2⟩
  -- the step function
  have hfs : IsFutureSet ((Ω n).over U) (A n) := fun a ha y hy ↦ Relation.TransGen.trans ha hy
  obtain ⟨F, hFs, hF01, hF1, hF0, hFC⟩ := hfs.exists_step (C := P.causal.over hKcl) (n := ∞) (by simp) le_rfl
    (fun p _ w hw ↦ ⟨hΩ.subset n hw.1, hKU hw.2⟩) hZcl.isOpen_compl (frontier_subset_closure.trans hAZ)
  -- the function `φ`
  set φ : M → ℝ := fun z ↦ (1 / (4 * s)) * (l (e z) - l q₀) + F z with hφ
  have hφΛ : ∀ z, φ z = Λ z / (4 * s) + F z := fun z ↦ by simp only [hφ, hΛ]; ring
  have hφs : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ φ e.source := by
    refine ContMDiffOn.add ?_ hFs.contMDiffOn
    have h1 : ContDiff ℝ ∞ fun q : E ↦ (1 / (4 * s)) * (l q - l q₀) := by fun_prop
    exact h1.contMDiff.comp_contMDiffOn (contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := ∞) (x := x₀))
  have hinc : ∀ b ∈ K, IncAt P.causal φ b := by
    intro b hb w hw
    obtain ⟨w', hw'⟩ := exists_chartVec_eq_of_mem hb.1.1 w
    obtain ⟨hd, h1⟩ := dAt_form hb.1.1 l (l q₀) (1 / (4 * s)) hw'
    rw [hφ, dAt_add hd ((hFs b).mdifferentiableAt (by simp)), h1]
    have h2 : 0 ≤ dAt F ⟨b, w⟩ := hFC b w ⟨hw, hb⟩
    have h3 : δ * ‖w'‖ ≤ l w' := hCform b hb.1 w' (by rw [hw']; exact Or.inl hw)
    have h4 : w' ≠ 0 := fun h0 ↦ by
      subst h0
      rw [chartVec_zero] at hw'
      have hr := (hreg ((chartAt E x₀).symm (chartAt E x₀ b))).zero_notMem
      refine hr ?_
      change (⟨_, 0⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ P.causal.carrier
      rw [hw']; exact hw
    have h5 : 0 < l w' := lt_of_lt_of_le (mul_pos hδ (norm_pos_iff.2 h4)) h3
    have h6 : 0 < 1 / (4 * s) := by positivity
    linarith [mul_pos h6 h5]
  -- the last bad point
  obtain ⟨b, ⟨hbK, hbG⟩, hbmax⟩ := (hKc.inter_right hGo.isClosed_compl).exists_isMaxOn ⟨x₀, hx₀K, hbad⟩
    (hφs.continuousOn.mono fun x hx ↦ hx.1.1.1)
  have hφb : 1 ≤ φ b := by
    have h1 : φ x₀ ≤ φ b := hbmax ⟨hx₀K, hbad⟩
    rwa [hφΛ x₀, hΛ0, hF1 x₀ hx₀A, zero_div, zero_add] at h1
  have hbZ : b ∉ Z := by
    intro hbZ
    have h1 : F b = 0 := hF0 b (fun h ↦ hAZ (subset_closure h) hbZ) (not_not.2 hbZ)
    rw [hφΛ, h1, add_zero, le_div_iff₀ (by positivity)] at hφb
    linarith [hbK.2.1]
  have hbW : b ∈ e.source ∧ Λ b < s ∧ Q b < ρ / 2 := by
    by_contra hc
    exact hbZ ⟨⟨hbK, hbG⟩, hc⟩
  -- near `b`, every bad point is in `K`
  set V : Opens M := ⟨{x | x ∈ e.source ∧ Λ x < s ∧ Q x < ρ / 2}, hWo⟩ with hV
  have hVK : (V : Set M) ⊆ K := fun x hx ↦ ⟨hQbig x hx.1 (lt_trans hx.2.2 (by linarith)), hx.2.1.le, hx.2.2.le⟩
  have hVU : V ≤ U := fun x hx ↦ hKU (hVK hx)
  have hfin := h V b hbW _ (𝓔.restrict hVU hv) φ (hφs.mono fun x hx ↦ hx.1) (hinc b hbK) fun z hz ↦ by
    have hzG : (z : M) ∈ G := by
      by_contra hc
      exact absurd (hbmax ⟨hVK z.2, hc⟩) (not_le.2 hz)
    exact hzG.self_of_nhds (hVU z.2)
  refine hbG ?_
  filter_upwards [hfin, V.isOpen.mem_nhds hbW] with z hz hzV _
  exact hz hzV

/-- **`thm:bridge`, the past half.** -/
theorem UniqueAcrossUp.determinedByPast [SigmaCompactSpace M] {P : ConePair E M}
    (hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x)) (h : UniqueAcrossUp P.causal 𝓔 u) :
    P.causality.DeterminedByPast 𝓔 u := by
  have h1 : P.reverse.causality.DeterminedByFuture 𝓔 u := by
    refine UniqueAcrossDown.determinedByFuture (P := P.reverse) (fun x ↦ ?_) h.reverse
    obtain ⟨l, hl⟩ := hreg x
    exact ⟨-l, fun v hv ↦ by simpa using hl (-v) hv⟩
  have h2 : P.reverse.causality.dual = P.causality := by
    rw [ConePair.reverse_causality]; rfl
  unfold Causality.DeterminedByFuture at h1
  rwa [h2] at h1

/-- **From hypersurfaces to order** (`thm:bridge`). `M` is of class `C^∞`, of finite dimension, Hausdorff, σ-compact; the closed cone
field of `P` has no full fibre. If `u` is unique across its hypersurfaces, the causality of `P` dominates the equation at `u`. -/
theorem UniqueAcross.dominates [SigmaCompactSpace M] {P : ConePair E M}
    (hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x)) (h : UniqueAcross P.causal 𝓔 u) : P.causality.Dominates 𝓔 u :=
  ⟨h.1.determinedByPast hreg, h.2.determinedByFuture hreg⟩

/-- `thm:bridge`, unfolded: `u` is determined by the past and by the future for the causality of `P`. -/
theorem UniqueAcross.determined [SigmaCompactSpace M] {P : ConePair E M}
    (hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x)) (h : UniqueAcross P.causal 𝓔 u) :
    P.causality.DeterminedByPast 𝓔 u ∧ P.causality.DeterminedByFuture 𝓔 u := h.dominates hreg

end Causal
