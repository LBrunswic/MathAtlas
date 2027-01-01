import Causal.Ode.Geometry
import Causal.CBG.Maximal

/-!
# The maximal solution of an ordinary differential equation, from the theorem of Choquet-Bruhat and Geroch

Target `T-loc-ode-maximal`, third file. No label of `ETT.tex` is marked. It is Theorem `thm:ode-maximal` (2) and Proposition
`prop:ode-end` of the lecture notes (`lectures/ett/14-ode.tex`):

> Let $(a,x_0)\in\Omega$. There are an open interval $\hat I$ which contains $a$, and a solution $\hat\xi$ on $\hat I$ with
> $\hat\xi(a)=x_0$, such that every solution $\xi$ on an interval $I$ which contains $a$, with $\xi(a)=x_0$, is the restriction of
> $\hat\xi$ to $I\subset\hat I$.

> Let $\beta=\sup\hat I$, and assume that $\beta<+\infty$. (1) When $t\to\beta$, $(t,\hat\xi(t))$ has no limit in $\Omega$. (2) If
> $f(t,\hat\xi(t))$ is bounded for $t$ close to $\beta$, then $\hat\xi(t)$ has a limit $y\in E$, and $(\beta,y)\notin\Omega$.

* `Ode.cbgGeometry F`: the `Causal.CBG.Geometry` of the solutions, by `ShortGeometry.toGeometry`. `Ode.cbgKGeometry F`: with the second
  relation, a `Causal.CBG.KGeometry`.
* `Ode.Structure.IsMor.isCauchyEmbedding`: every morphism of connected Hausdorff spaces is a Cauchy embedding, a Cauchy surface being a point.
* `Ode.exists_maximalExtension`: the maximal Cauchy extension of an open interval with a solution, **from `Causal.CBG.cbg`**, read on intervals.
* `Ode.Maximal`, **`Ode.exists_maximal_solution`**: the maximal solution. `Ode.Maximal.unique`.
* `Ode.Maximal.not_tendsto`, `Ode.Maximal.exists_tendsto_of_bounded`: its end; `Ode.Maximal.not_tendsto_past`,
  `Ode.Maximal.exists_tendsto_of_bounded_past`: its beginning, by time reversal (`Ode.Maximal.rev`).

## Hypothesis checklist

| the notes | here |
|---|---|
| `E` a separable Banach space | ⚠ weakened: complete, not separable |
| `I` an interval, not reduced to a point | ⚠ weakened: any order-connected set which contains `a`, `{a}` included |
| `β = sup Î < +∞` | ✓ `IsLUB I β` |
| `t → β` | ✓ `𝓝[<] β`; near `β`, `t < β` is `t ∈ Î` |

## SCOPE (disclosed)

* The union of the solutions is taken nowhere: `Î` is the image by the time of the maximal Cauchy extension of a small interval, given by `cbg`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.Ode

open Set Topology Filter Function TopologicalSpace
open scoped NNReal

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## 1. The theorem of Choquet-Bruhat and Geroch for the solutions -/

/-- **The geometry of the solutions, for the theorem of Choquet-Bruhat and Geroch.** -/
noncomputable def cbgGeometry (F : Field E) [CompleteSpace E] : CBG.Geometry.{u} :=
  (geometry F).toGeometry (geometry_rigid F) (geometry_restartFuture F) (geometry_restartPast F)

/-- **The geometry of the solutions, with the second relation**: push-up holds, and each point is a limit of points of its chronological
future and of its chronological past (`KGeometry.ofGeometry`). -/
noncomputable def cbgKGeometry (F : Field E) [CompleteSpace E] : CBG.KGeometry.{u} :=
  .ofGeometry (cbgGeometry F) fun s _ =>
    ⟨Structure.pushUp s, fun x => (Structure.mem_closure_Iplus_Iminus s x).1, fun x => Or.inl (Structure.mem_closure_Iplus_Iminus s x).2⟩

variable {F : Field E}

/-- **Every morphism between connected Hausdorff spaces is a Cauchy embedding**: a point is a Cauchy surface of each of them. -/
theorem Structure.IsMor.isCauchyEmbedding {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [ConnectedSpace M]
    [T2Space N] [ConnectedSpace N] {s : Structure F M} {t : Structure F N} {f : M → N} (h : s.IsMor t ⊤ f) :
    IsCauchyEmbedding s.causality t.causality f where
  globallyHyperbolic_source := s.globallyHyperbolic
  globallyHyperbolic_target := t.globallyHyperbolic
  isEMorphism := h.isEMorphismOn
  injective x y hxy := s.injective_time (by rw [← h.time_eq x trivial, ← h.time_eq y trivial, hxy])
  exists_cauchy := by
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    exact ⟨{x}, s.isCauchySurface_singleton x, by rw [image_singleton]; exact t.isCauchySurface_singleton (f x)⟩

/-- An open interval is a connected space. -/
theorem connectedSpace_ulift {J : Opens ℝ} (hJ : (J : Set ℝ).OrdConnected) {a : ℝ} (ha : a ∈ J) : ConnectedSpace (ULift.{u} J) := by
  haveI : ConnectedSpace J := isConnected_iff_connectedSpace.1 ⟨⟨a, ha⟩, hJ.isPreconnected⟩
  exact (Homeomorph.ulift.{u} (X := J)).symm.surjective.connectedSpace (Homeomorph.ulift.{u} (X := J)).symm.continuous

/-- **The maximal Cauchy extension of an open interval with a solution**, by the theorem of Choquet-Bruhat and Geroch (`Causal.CBG.cbg`): it is
an open interval with a solution, and it contains every open interval with a solution which extends the given one. -/
theorem exists_maximalExtension [CompleteSpace E] {I₀ : Opens ℝ} (hI₀ : (I₀ : Set ℝ).OrdConnected) {a : ℝ} (ha : a ∈ I₀) {ξ₀ : ℝ → E}
    (h₀ : F.IsSolution I₀ ξ₀) :
    ∃ (I : Opens ℝ) (ξ : ℝ → E), (I : Set ℝ).OrdConnected ∧ F.IsSolution I ξ ∧ I₀ ≤ I ∧ EqOn ξ₀ ξ I₀ ∧
      ∀ (J : Opens ℝ) (ζ : ℝ → E), (J : Set ℝ).OrdConnected → F.IsSolution J ζ → I₀ ≤ J → EqOn ξ₀ ζ I₀ → J ≤ I ∧ EqOn ζ ξ J := by
  haveI := connectedSpace_ulift.{u} hI₀ ha
  let s₀ : Structure F (ULift.{u} I₀) := ofSolution I₀ ξ₀ h₀
  haveI := s₀.secondCountable
  obtain ⟨Mbar, hM⟩ := CBG.cbg (𝔊 := cbgGeometry F) s₀ s₀.globallyHyperbolic (s₀.isCauchySurface_singleton ⟨⟨a, ha⟩⟩)
  let t : Structure F Mbar.carrier := Mbar.str
  have hemb : s₀.IsMor t ⊤ Mbar.emb := Mbar.isMor
  obtain ⟨ξ, hξ, hξt⟩ := t.exists_isSolution_range
  -- an interval with a solution which has a morphism to `Mbar` is a part of the interval of `Mbar`
  have key : ∀ (J : Opens ℝ) (ζ : ℝ → E) (hζ : F.IsSolution J ζ) (f : ULift.{u} J → Mbar.carrier),
      (ofSolution J ζ hζ).IsMor t ⊤ f → ∀ x ∈ J, x ∈ range t.time ∧ ζ x = ξ x := by
    intro J ζ hζ f hf x hx
    have h1 : t.time (f ⟨⟨x, hx⟩⟩) = x := hf.time_eq ⟨⟨x, hx⟩⟩ trivial
    have h2 : t.val (f ⟨⟨x, hx⟩⟩) = ζ x := hf.val_eq ⟨⟨x, hx⟩⟩ trivial
    exact ⟨⟨_, h1⟩, by rw [← h2, ← hξt, h1]⟩
  refine ⟨⟨range t.time, t.isLocalHomeomorph.isOpenMap.isOpen_range⟩, ξ, t.ordConnected_range, hξ,
    fun x hx => (key I₀ ξ₀ h₀ _ hemb x hx).1, fun x hx => (key I₀ ξ₀ h₀ _ hemb x hx).2, fun J ζ hJ hζ hIJ he => ?_⟩
  haveI := connectedSpace_ulift.{u} hJ (hIJ ha)
  -- `J` is a Cauchy extension of `I₀`
  let ι : ULift.{u} I₀ → ULift.{u} J := fun x => ⟨⟨x.down, hIJ x.down.2⟩⟩
  have hι : s₀.IsMor (ofSolution J ζ hζ) ⊤ ι := by
    refine ⟨Continuous.continuousOn ?_, fun x _ => rfl, fun x _ => (he x.down.2).symm⟩
    exact continuous_uliftUp.comp ((continuous_subtype_val.comp continuous_uliftDown).subtype_mk _)
  haveI := (ofSolution J ζ hζ : Structure F (ULift.{u} J)).secondCountable
  let N : CBG.Dev (cbgGeometry F).toPreGeometry s₀ :=
    { carrier := ULift.{u} J, str := ofSolution J ζ hζ, emb := ι, isCauchyEmbedding := hι.isCauchyEmbedding, isMor := hι }
  obtain ⟨f, ⟨hf, -⟩, -⟩ := hM N
  exact ⟨fun x hx => (key J ζ hζ f hf x hx).1, fun x hx => (key J ζ hζ f hf x hx).2⟩

/-! ## 2. The maximal solution -/

/-- **`ξ` on `I` is the maximal solution with the value `x₀` at the time `a`**: `I` is an open interval which contains `a`, and every solution on an
interval which contains `a`, with the value `x₀` at `a`, is the restriction of `ξ` to a part of `I`. -/
structure Maximal (F : Field E) (a : ℝ) (x₀ : E) (I : Set ℝ) (ξ : ℝ → E) : Prop where
  isOpen : IsOpen I
  ordConnected : I.OrdConnected
  mem : a ∈ I
  isSolution : F.IsSolution I ξ
  apply_eq : ξ a = x₀
  maximal : ∀ (J : Set ℝ) (ζ : ℝ → E), J.OrdConnected → a ∈ J → F.IsSolution J ζ → ζ a = x₀ → J ⊆ I ∧ EqOn ζ ξ J

/-- **The maximal solution** (`thm:ode-maximal` (2)). The open interval is given by the theorem of Choquet-Bruhat and Geroch: it is the maximal Cauchy
extension of a small interval on which there is a solution. -/
theorem exists_maximal_solution [CompleteSpace E] {a : ℝ} {x₀ : E} (h : (a, x₀) ∈ F.dom) :
    ∃ (I : Set ℝ) (ξ : ℝ → E), Maximal F a x₀ I ξ := by
  obtain ⟨N, hN, ε, hε, hsol⟩ := exists_solution h
  obtain ⟨ξ₀, hξ₀, h₀⟩ := hsol _ (mem_of_mem_nhds hN)
  simp only at hξ₀ h₀
  let I₀ : Opens ℝ := ⟨Ioo (a - ε) (a + ε), isOpen_Ioo⟩
  have ha : a ∈ I₀ := ⟨by linarith, by linarith⟩
  have hI₀ : (I₀ : Set ℝ).OrdConnected := ordConnected_Ioo
  have h₀' : F.IsSolution I₀ ξ₀ := h₀.mono Ioo_subset_Icc_self
  obtain ⟨I, ξ, hI, hξ, hle, heq, hmax⟩ := exists_maximalExtension hI₀ ha h₀'
  -- an open interval with a solution is in `I`: it has a common extension with `I₀`, the maximal one of the intersection
  have hopen : ∀ (J : Opens ℝ) (ζ : ℝ → E), (J : Set ℝ).OrdConnected → a ∈ J → F.IsSolution J ζ → ζ a = x₀ → J ≤ I := by
    intro J ζ hJ haJ hζ hζa
    have hJI : F.IsSolution (J ⊓ I₀ : Opens ℝ) ζ := hζ.mono inter_subset_left
    have hord : ((J ⊓ I₀ : Opens ℝ) : Set ℝ).OrdConnected := hJ.inter hI₀
    have hζξ : EqOn ζ ξ₀ (J ⊓ I₀ : Opens ℝ) :=
      Solution.eqOn hord hJI (h₀'.mono inter_subset_right) ⟨haJ, ha⟩ (hζa.trans hξ₀.symm)
    obtain ⟨K, κ, hK, hκ, -, -, hKmax⟩ := exists_maximalExtension hord ⟨haJ, ha⟩ hJI
    have h1 := hKmax J ζ hJ hζ inf_le_left (eqOn_refl _ _)
    have h2 := hKmax I₀ ξ₀ hI₀ h₀' inf_le_right hζξ
    exact h1.1.trans (hmax K κ hK hκ h2.1 h2.2).1
  have hξa : ξ a = x₀ := (heq ha).symm.trans hξ₀
  refine ⟨I, ξ, I.isOpen, hI, hle ha, hξ, hξa, fun J ζ hJ haJ hζ hζa => ?_⟩
  have hJI : J ⊆ I := by
    intro t ht
    obtain ⟨δ, hδ, θ, hθ, hθζ⟩ := exists_extension min_le_max (hζ.mono (hJ.uIcc_subset haJ ht))
    refine hopen ⟨Ioo (min a t - δ) (max a t + δ), isOpen_Ioo⟩ θ ordConnected_Ioo ?_ (hθ.mono Ioo_subset_Icc_self)
      ((hθζ left_mem_uIcc).trans hζa) ?_
    · exact ⟨by linarith [min_le_left a t], by linarith [le_max_left a t]⟩
    · exact ⟨by linarith [min_le_right a t], by linarith [le_max_right a t]⟩
  exact ⟨hJI, Solution.eqOn hJ hζ (hξ.mono hJI) haJ (hζa.trans hξa.symm)⟩

namespace Maximal

variable {a : ℝ} {x₀ : E} {I : Set ℝ} {ξ : ℝ → E}

/-- There is one maximal solution. -/
theorem unique {I' : Set ℝ} {ξ' : ℝ → E} (h : Maximal F a x₀ I ξ) (h' : Maximal F a x₀ I' ξ') : I = I' ∧ EqOn ξ ξ' I :=
  have h1 := h'.maximal I ξ h.ordConnected h.mem h.isSolution h.apply_eq
  ⟨h1.1.antisymm (h.maximal I' ξ' h'.ordConnected h'.mem h'.isSolution h'.apply_eq).1, h1.2⟩

/-! ## 3. The end of a maximal solution -/

theorem Ico_subset (h : Maximal F a x₀ I ξ) {β : ℝ} (hβ : IsLUB I β) : a < β ∧ Ico a β ⊆ I := by
  have hlt : ∀ t ∈ I, t < β := fun t ht => by
    obtain ⟨r, hr, hsub⟩ := exists_Ico_subset_of_mem_nhds (h.isOpen.mem_nhds ht) (exists_gt t)
    obtain ⟨s, hs, hs'⟩ := exists_between hr
    exact hs.trans_le (hβ.1 (hsub ⟨hs.le, hs'⟩))
  refine ⟨hlt a h.mem, fun t ht => ?_⟩
  obtain ⟨s, hs, hts, -⟩ := hβ.exists_between ht.2
  exact h.ordConnected.out h.mem hs ⟨ht.1, hts.le⟩

variable [CompleteSpace E]

/-- **The maximal solution has no limit in the domain, at the end of its interval** (`prop:ode-end` (1)). -/
theorem not_tendsto (h : Maximal F a x₀ I ξ) {β : ℝ} (hβ : IsLUB I β) {p : ℝ × E}
    (hp : Tendsto (fun t => (t, ξ t)) (𝓝[<] β) (𝓝 p)) : p ∉ F.dom := by
  intro hpd
  obtain ⟨haβ, hsub⟩ := h.Ico_subset hβ
  obtain ⟨N, hN, ε, hε, hsol⟩ := exists_solution hpd
  obtain ⟨t, ht, ht'⟩ := ((hp.eventually hN).and (Ioo_mem_nhdsLT (max_lt haβ (by linarith : β - ε < β)))).exists
  have hat : a < t := (le_max_left _ _).trans_lt ht'.1
  have hεt : β - ε < t := (le_max_right _ _).trans_lt ht'.1
  obtain ⟨ζ, hζt, hζ⟩ := hsol _ ht
  simp only at hζt hζ
  have h1 := (h.isSolution.mono ((Icc_subset_Ico_right ht'.2).trans hsub)).piecewise hat.le (by linarith : t ≤ t + ε)
    (hζ.mono (Icc_subset_Icc (by linarith) le_rfl)) hζt.symm
  have h2 := (h.maximal _ _ ordConnected_Icc ⟨le_rfl, by linarith⟩ h1 (by simp only [hat.le, if_true]; exact h.apply_eq)).1
    (right_mem_Icc.2 (by linarith))
  linarith [hβ.1 h2]

/-- **If the speed is bounded near the end, the maximal solution has a limit there, out of the domain** (`prop:ode-end` (2)). -/
theorem exists_tendsto_of_bounded (h : Maximal F a x₀ I ξ) {β : ℝ} (hβ : IsLUB I β) {K : ℝ}
    (hK : ∀ᶠ t in 𝓝[<] β, ‖F (t, ξ t)‖ ≤ K) : ∃ y : E, Tendsto ξ (𝓝[<] β) (𝓝 y) ∧ (β, y) ∉ F.dom := by
  obtain ⟨haβ, hsub⟩ := h.Ico_subset hβ
  obtain ⟨b, hb, hbK⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' haβ).1 hK
  let c := max a b
  have hcβ : c < β := max_lt haβ hb
  have hsub' : Ioo c β ⊆ I := fun t ht => hsub ⟨((le_max_left a b).trans_lt ht.1).le, ht.2⟩
  have hlip : LipschitzOnWith K.toNNReal ξ (Ioo c β) :=
    (convex_Ioo c β).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (fun t ht => ((h.isSolution t (hsub' ht)).2.mono hsub'))
      fun t ht => by
        rw [← NNReal.coe_le_coe, coe_nnnorm]
        exact (hbK ⟨(le_max_right a b).trans_lt ht.1, ht.2⟩).trans (Real.le_coe_toNNReal K)
  have hle : 𝓝[<] β ≤ 𝓟 (Ioo c β) := le_principal_iff.2 (Ioo_mem_nhdsLT hcβ)
  obtain ⟨y, hy⟩ := cauchy_map_iff_exists_tendsto.1
    ((cauchy_nhds.mono (nhdsWithin_le_nhds : 𝓝[<] β ≤ 𝓝 β)).map_of_le hlip.uniformContinuousOn hle)
  exact ⟨y, hy, h.not_tendsto hβ ((tendsto_id.mono_right nhdsWithin_le_nhds).prodMk_nhds hy)⟩

omit [CompleteSpace E] in
/-- Time reversal of a maximal solution. -/
theorem rev (h : Maximal F a x₀ I ξ) : Maximal F.rev (-a) x₀ (-I) (fun t => ξ (-t)) where
  isOpen := h.isOpen.neg
  ordConnected := ⟨fun x hx y hy z hz => h.ordConnected.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩
  mem := by simpa using h.mem
  isSolution := h.isSolution.rev
  apply_eq := by simpa using h.apply_eq
  maximal J ζ hJ haJ hζ hζa := by
    have h1 := h.maximal (-J) (fun t => ζ (-t)) ⟨fun x hx y hy z hz => hJ.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩ haJ hζ.of_rev hζa
    exact ⟨fun t ht => h1.1 (by simpa using ht), fun t ht => by simpa using h1.2 (x := -t) (by simpa using ht)⟩

/-- The maximal solution has no limit in the domain at the beginning of its interval: `not_tendsto` with the time reversed. -/
theorem not_tendsto_past (h : Maximal F a x₀ I ξ) {α : ℝ} (hα : IsGLB I α) {p : ℝ × E}
    (hp : Tendsto (fun t => (t, ξ t)) (𝓝[>] α) (𝓝 p)) : p ∉ F.dom := by
  have h1 : Tendsto (fun t : ℝ => (t, ξ (-t))) (𝓝[<] (-α)) (𝓝 (-p.1, p.2)) := by
    have h2 := hp.comp (tendsto_neg_nhdsLT_neg (a := α))
    have h3 : Continuous fun q : ℝ × E => (-q.1, q.2) := by fun_prop
    simpa [Function.comp_def] using (h3.tendsto p).comp h2
  have h2 := h.rev.not_tendsto hα.neg h1
  simpa [Field.mem_rev_dom] using h2

/-- If the speed is bounded near the beginning, the maximal solution has a limit there, out of the domain. -/
theorem exists_tendsto_of_bounded_past (h : Maximal F a x₀ I ξ) {α : ℝ} (hα : IsGLB I α) {K : ℝ}
    (hK : ∀ᶠ t in 𝓝[>] α, ‖F (t, ξ t)‖ ≤ K) : ∃ y : E, Tendsto ξ (𝓝[>] α) (𝓝 y) ∧ (α, y) ∉ F.dom := by
  obtain ⟨y, hy, hy'⟩ := h.rev.exists_tendsto_of_bounded hα.neg (K := K) (by
    filter_upwards [(tendsto_neg_nhdsLT_neg (a := α)).eventually hK] with t ht
    rwa [Field.rev_apply, norm_neg])
  refine ⟨y, ?_, by simpa [Field.mem_rev_dom] using hy'⟩
  simpa [Function.comp_def] using hy.comp (tendsto_neg_nhdsGT (a := α))

end Maximal

end Causal.Ode
