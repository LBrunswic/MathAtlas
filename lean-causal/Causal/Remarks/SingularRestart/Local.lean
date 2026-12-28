import Causal.VerticalBox
import Causal.Remarks.SingularRigid
import Causal.Remarks.SingularVecteur
import Causal.Remarks.SingularRowsSplitting
import Causal.Splitting

/-!
# The charts of an `E_{≥0}`-manifold used by the restart

ETT programme, layer 3 (T-loc-singular-restart). **No label is marked.**

* `flat_vertical`, `model_vertical`: in `E^{1,2}`, and in a model `E_κ`, `κ ≥ 0`, read in `(t, z)` (`(τ, z)` on `E₀`), the
  vertical lines are causal curves, the singular line and the others.
* `Screw o`: the rotation-translations of the model `E_κ`, as a.e. isomorphisms. `exists_screw_eq`: near a singular
  point an a.e. isomorphism chart of the model into itself is one (`prop:isom`, local form); `Screw.eq_of_eventually`: two of
  them which agree near a point of the line are equal.
* `isAEChart_flat_smul`: `e'⁻¹ ∘ g ∘ e` is an a.e. isomorphism chart, for flat charts `e`, `e'` and an isometry `g`.
* `exists_chart_of_act`: **a morphism `ψ` known along a segment ending at `p`, with `ψ → q` along it, is near the segment
  one a.e. isomorphism chart whose source contains `p`.** `exists_chart_of_sing` at a singular `p`, `exists_chart_of_reg` at a
  regular one.

## SCOPE (disclosed)

* `prop:isom` is that of `brunswic2021cauchy`, not an ETT label. Only its local form at a singular point is used
  (`BPrimeEAlpha.exists_eqOn_rotShift`, `BPrimeE0.exists_eqOn_rotE0_tauShift`).
* `exists_chart_of_act` takes the limit `ψ → q` along the segment as a hypothesis; it is `Causal.CBG.CorrSide.tendsto` in the use.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter TopologicalSpace SingularSmooth SingularRigid VerticalBox

namespace SingularRestart

universe u v

theorem model_vertical : ∀ (o : Option {κ : ℝ // 0 < κ}) (z : ℂ) (a b : ℝ),
    (massAModelCausality o).CausalCurveOn ⊤ (fun t => (modelCoord o).symm (t, z)) a b
  | none, z, a, b => by
    have h := (SingularRowsSplitting.causalCurveIn_tauFlow (((0 : ℝ), z) : E0)).curve a trivial b trivial
    refine CurveOn.congr h fun t _ => ?_
    exact Prod.ext (zero_add t) rfl
  | some κ, z, a, b => by
    haveI : Fact (0 < κ.1) := ⟨κ.2⟩
    exact staticCausality.causalCurveOn_graph (X := Cone κ.1) (W := ⊤) (γ := fun _ => (coneHomeo κ.1).symm z)
      ⟨fun _ _ _ _ => by simp only [dist_self]; positivity, fun _ _ => trivial⟩

theorem flat_vertical (z : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    (minkowski 2).CausalCurveOn ⊤ (fun t => ((t, z) : Minkowski 2)) a b := by
  have h := ((minkowski_isCausalFlow (d := 2)).inextensible ((0 : ℝ), z)).1.curve a trivial b trivial
  refine CurveOn.congr h fun t _ => ?_
  rw [minkowskiTimeFlow_apply]
  exact Prod.ext (zero_add t) rfl

/-! ### The rotation-translations of a model -/

/-- The rotation-translations of the model `o`: `(t, z) ↦ (t + s, ζz)`, `|ζ| = 1`, as a.e. isomorphisms. -/
def Screw (o : Option {κ : ℝ // 0 < κ}) : Type :=
  {g : MassAModel o ≃ₜ MassAModel o // IsAEChart (Flat.isom 2) (Minkowski 2) g.toOpenPartialHomeomorph ∧
    ∃ (s : ℝ) (ζ : ℂ), ‖ζ‖ = 1 ∧
      ∀ x, modelCoord o (g x) = ((modelCoord o x).1 + s, ζ * (modelCoord o x).2)}

/-- **`prop:isom`, local form**: near a singular point an a.e. isomorphism chart of a model into itself is a
rotation-translation. -/
theorem exists_screw_eq : ∀ (o : Option {κ : ℝ // 0 < κ}) {ψ : OpenPartialHomeomorph (MassAModel o) (MassAModel o)},
    IsAEChart (Flat.isom 2) (Minkowski 2) ψ → ∀ {x : MassAModel o}, x ∈ ψ.source →
      x ∈ Sing (Flat.isom 2) (Minkowski 2) (MassAModel o) → ∃ g : Screw o, ∀ᶠ y in 𝓝 x, ψ y = g.1 y
  | none, ψ, hψ, x, hx, hxs => by
    obtain ⟨φ, t, O, hxO, -, heq⟩ := BPrimeE0.exists_eqOn_rotE0_tauShift (ψ := ψ) hψ hx
      ((SFALocal.mem_sing_e0_iff x).1 hxs)
    refine ⟨⟨(E0.tauShift t).trans (E0.rotE0 φ), BPrimeE0.isAEChart_rotE0_tauShift φ t, t,
      Complex.exp (φ * Complex.I), Complex.norm_exp_ofReal_mul_I φ, fun _ => rfl⟩, ?_⟩
    filter_upwards [O.isOpen.mem_nhds hxO] with y hy
    exact heq y hy
  | some κ, ψ, hψ, x, hx, hxs => by
    haveI : Fact (0 < κ.1) := ⟨κ.2⟩
    obtain ⟨h1, h2⟩ := SFALocal.massive_mem_sing (κ := κ.1) hxs
    obtain ⟨s, c, O, hxO, -, heq⟩ := BPrimeEAlpha.exists_eqOn_rotShift (α := κ.1) h1 (ψ := ψ) hψ hx h2
    refine ⟨⟨BPrimeEAlpha.rotShift s c, BPrimeEAlpha.isAEChart_rotShift h1 s c, s, (AddCircle.toCircle c : ℂ),
      Circle.norm_coe _, fun y => ?_⟩, ?_⟩
    · show massiveCoord κ.1 _ = _
      rw [BPrimeEAlpha.rotShift_apply]
      exact Prod.ext rfl (coneCoord_rot c y.2)
    · filter_upwards [O.isOpen.mem_nhds hxO] with y hy
      exact heq y hy

/-- Two rotation-translations which agree near a point are equal. -/
theorem Screw.eq_of_eventually {o : Option {κ : ℝ // 0 < κ}} {g g' : Screw o} {x : MassAModel o}
    (h : ∀ᶠ y in 𝓝 x, g.1 y = g'.1 y) : g = g' := by
  obtain ⟨s, ζ, -, hs⟩ := g.2.2
  obtain ⟨s', ζ', -, hs'⟩ := g'.2.2
  -- read at two points of a small vertical disc
  have hz : ∀ᶠ z in 𝓝 (modelCoord o x), g.1 ((modelCoord o).symm z) = g'.1 ((modelCoord o).symm z) :=
    ((modelCoord o).symm.continuous.tendsto' _ _ ((modelCoord o).symm_apply_apply x)).eventually h
  have hz' : ∀ᶠ z in 𝓝 (modelCoord o x), s = s' ∧ (ζ - ζ') * z.2 = 0 := hz.mono fun z hz => by
    have h1 := congrArg (modelCoord o) hz
    rw [hs, hs', (modelCoord o).apply_symm_apply] at h1
    have h2 := congrArg Prod.fst h1
    have h3 := congrArg Prod.snd h1
    simp only at h2 h3
    exact ⟨by linarith, by rw [sub_mul, h3, sub_self]⟩
  have hss := hz'.self_of_nhds.1
  have hζ : ζ = ζ' := by
    by_contra hne
    have h0 : ∀ᶠ w in 𝓝 (modelCoord o x).2, w = 0 := by
      have hc : Tendsto (fun w : ℂ => ((modelCoord o x).1, w)) (𝓝 (modelCoord o x).2) (𝓝 (modelCoord o x)) :=
        (Continuous.prodMk_right _).tendsto _
      exact (hc.eventually hz').mono fun w hw => (mul_eq_zero.1 hw.2).resolve_left (sub_ne_zero.2 hne)
    have h1 : (modelCoord o x).2 = 0 := h0.self_of_nhds
    rw [h1] at h0
    have h2 : ({0} : Set ℂ) ∈ 𝓝 (0 : ℂ) := h0
    exact (infinite_of_mem_nhds 0 h2) (finite_singleton 0)
  subst hss hζ
  refine Subtype.ext (Homeomorph.ext fun y => (modelCoord o).injective ?_)
  exact (hs y).trans (hs' y).symm

/-! ### One chart along a segment -/

section Along

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]
  {N : Type v} [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N]
  {U : Opens M} {ψ : M → N} {p : M} {q : N} {b : ℝ → M} {t₁ t₀ : ℝ}

/-- **One a.e. isomorphism chart along a segment ending at `p`**, for charts `e` at `p`, `e'` at `q` into a space `X` and a
family of homeomorphisms of `X` which read `ψ` locally, determined by their germs on the segment. -/
theorem exists_chart_of_act {X Γ : Type*} [TopologicalSpace X] [T2Space X] {act : Γ → X ≃ₜ X}
    {e : OpenPartialHomeomorph M X} {e' : OpenPartialHomeomorph N X}
    (hAE : ∀ g, IsAEChart (Flat.isom 2) (Minkowski 2) ((e.trans (act g).toOpenPartialHomeomorph).trans e'.symm))
    (hψ : ∀ x ∈ U, ContinuousAt ψ x) (ht : t₁ < t₀) (hb : ∀ t ∈ Ioo t₁ t₀, ContinuousAt b t)
    (hbU : ∀ t ∈ Ioo t₁ t₀, b t ∈ U ∧ b t ∈ e.source ∧ ψ (b t) ∈ e'.source) (hp : p ∈ e.source)
    (hq : q ∈ e'.source) (hbp : Tendsto b (𝓝[<] t₀) (𝓝 p)) (hbq : Tendsto (fun t => ψ (b t)) (𝓝[<] t₀) (𝓝 q))
    (hloc : ∀ t ∈ Ioo t₁ t₀, ∃ g, ∀ᶠ x in 𝓝 (b t), e' (ψ x) = act g (e x))
    (huniq : ∀ t ∈ Ioo t₁ t₀, ∀ g g', (∀ᶠ x in 𝓝 (b t), act g (e x) = act g' (e x)) → g = g') :
    ∃ χ : OpenPartialHomeomorph M N, IsAEChart (Flat.isom 2) (Minkowski 2) χ ∧ p ∈ χ.source ∧
      ∀ t ∈ Ioo t₁ t₀, ∀ᶠ x in 𝓝 (b t), χ x = ψ x := by
  obtain ⟨g, hg⟩ := exists_const_along (act := fun g x => act g x) (f := e) (f' := fun x => e' (ψ x)) ht hb hloc huniq
  -- at the end of the segment
  have hev : ∀ᶠ t in 𝓝[<] t₀, e' (ψ (b t)) = act g (e (b t)) := by
    filter_upwards [Ioo_mem_nhdsLT ht] with t ht' using (hg t ht').self_of_nhds
  have h1 : Tendsto (fun t => e' (ψ (b t))) (𝓝[<] t₀) (𝓝 (e' q)) := (e'.continuousAt hq).tendsto.comp hbq
  have h2 : Tendsto (fun t => act g (e (b t))) (𝓝[<] t₀) (𝓝 (act g (e p))) :=
    ((act g).continuous.tendsto _).comp ((e.continuousAt hp).tendsto.comp hbp)
  have hend : act g (e p) = e' q := tendsto_nhds_unique h2 (h1.congr' hev)
  refine ⟨_, hAE g, ?_, fun t ht' => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
    refine ⟨⟨hp, trivial⟩, ?_⟩
    show act g (e p) ∈ e'.target
    rw [hend]; exact e'.map_source hq
  · obtain ⟨h3, h4, h5⟩ := hbU t ht'
    filter_upwards [hg t ht', (hψ _ h3).eventually (e'.open_source.mem_nhds h5)] with x h6 h7
    show e'.symm (act g (e x)) = ψ x
    rw [← h6, e'.left_inv h7]

/-- **At a singular point.** -/
theorem exists_chart_of_sing {o : Option {κ : ℝ // 0 < κ}} {e : OpenPartialHomeomorph M (MassAModel o)}
    {e' : OpenPartialHomeomorph N (MassAModel o)} (he : IsAEChart (Flat.isom 2) (Minkowski 2) e)
    (he' : IsAEChart (Flat.isom 2) (Minkowski 2) e') (hψ : IsMorOn (Flat.isom 2) (Minkowski 2) U ψ) (ht : t₁ < t₀)
    (hb : ∀ t ∈ Ioo t₁ t₀, ContinuousAt b t)
    (hbU : ∀ t ∈ Ioo t₁ t₀, b t ∈ U ∧ b t ∈ e.source ∧ ψ (b t) ∈ e'.source)
    (hbs : ∀ t ∈ Ioo t₁ t₀, b t ∈ Sing (Flat.isom 2) (Minkowski 2) M) (hp : p ∈ e.source) (hq : q ∈ e'.source)
    (hbp : Tendsto b (𝓝[<] t₀) (𝓝 p)) (hbq : Tendsto (fun t => ψ (b t)) (𝓝[<] t₀) (𝓝 q)) :
    ∃ χ : OpenPartialHomeomorph M N, IsAEChart (Flat.isom 2) (Minkowski 2) χ ∧ p ∈ χ.source ∧
      ∀ t ∈ Ioo t₁ t₀, ∀ᶠ x in 𝓝 (b t), χ x = ψ x := by
  haveI : T2Space (MassAModel o) := (modelCoord o).symm.t2Space
  refine exists_chart_of_act (act := fun g : Screw o => g.1) (fun g => (he.trans g.2.1).trans he'.symm)
    (fun x hx => hψ.continuousAt hx) ht hb hbU hp hq hbp hbq (fun t ht' => ?_) fun t ht' g g' h => ?_
  · obtain ⟨h1, h2, h3⟩ := hbU t ht'
    obtain ⟨χ, hχ, hbχ, hev⟩ := hψ _ h1
    have hθ := (he.symm.trans hχ).trans he'
    have hmem : e (b t) ∈ ((e.symm.trans χ).trans e').source := by
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
      refine ⟨⟨e.map_source h2, ?_⟩, ?_⟩
      · show e.symm (e (b t)) ∈ χ.source
        rwa [e.left_inv h2]
      · show χ (e.symm (e (b t))) ∈ e'.source
        rwa [e.left_inv h2, ← hev.self_of_nhds]
    obtain ⟨g, hg⟩ := exists_screw_eq o hθ hmem fun h => hbs t ht' ((he.mem_reg_iff h2).2 h)
    refine ⟨g, ?_⟩
    filter_upwards [hev, (e.continuousAt h2).eventually hg, e.open_source.mem_nhds h2] with x h4 h5 h6
    rw [← h5, h4]
    show _ = e' (χ (e.symm (e x)))
    rw [e.left_inv h6]
  · obtain ⟨-, h2, -⟩ := hbU t ht'
    refine Screw.eq_of_eventually (x := e (b t)) ?_
    rw [← e.map_nhds_eq h2]
    exact h

/-- A map which reads as an isometry `k` in two flat charts induces a morphism on regular points. -/
theorem isRegularOn_flat_smul {c : OpenPartialHomeomorph M (Minkowski 2)} {c' : OpenPartialHomeomorph N (Minkowski 2)}
    (hc : c ∈ aeAtlas (Flat.isom 2) (Minkowski 2) M) (hc' : c' ∈ aeAtlas (Flat.isom 2) (Minkowski 2) N)
    (k : Flat.isom 2) {f : M → N} {W : Set M} (hW : IsOpen W) (hWc : W ⊆ c.source)
    (hf : ∀ x ∈ W, k • c x ∈ c'.target ∧ f x = c'.symm (k • c x)) :
    IsRegularOn (Flat.isom 2) (aeAtlas (Flat.isom 2) (Minkowski 2) M)
      (aeAtlas (Flat.isom 2) (Minkowski 2) N) f (W ∩ Reg (Flat.isom 2) (Minkowski 2) M) := by
  have hval : ∀ x ∈ W, f x ∈ c'.source ∧ c' (f x) = k • c x := fun x hx => by
    obtain ⟨h1, h2⟩ := hf x hx
    rw [h2]; exact ⟨c'.map_target h1, c'.right_inv h1⟩
  refine IsRegularOn.of_exists (isMaximalAEAtlas_aeAtlas _ _ M).1.1 (isMaximalAEAtlas_aeAtlas _ _ N).1.1
    (hW.inter (isOpen_reg _ _ M)) (fun x hx => hx.2) (fun x hx => mem_support.2 ⟨c', hc', (hval x hx.1).1⟩)
    (fun x hx => ContinuousAt.continuousWithinAt ?_) fun x hx => ⟨c, hc, c', hc', hWc hx.1, (hval x hx.1).1, k, ?_⟩
  · have h0 : ContinuousAt (fun y => k • c y) x := (c.continuousAt (hWc hx.1)).const_smul k
    have h1 : ContinuousAt (fun y => c'.symm (k • c y)) x :=
      ContinuousAt.comp (f := fun y => k • c y) (c'.continuousAt_symm (hf x hx.1).1) h0
    refine h1.congr ?_
    filter_upwards [hW.mem_nhds hx.1] with y hy using (hf y hy).2.symm
  · filter_upwards [hW.mem_nhds hx.1] with y hy using (hval y hy).2

/-- `e'⁻¹ ∘ g ∘ e` is an a.e. isomorphism chart, for flat charts `e`, `e'` and an isometry `g`. -/
theorem isAEChart_flat_smul {e : OpenPartialHomeomorph M (Minkowski 2)} {e' : OpenPartialHomeomorph N (Minkowski 2)}
    (he : e ∈ aeAtlas (Flat.isom 2) (Minkowski 2) M) (he' : e' ∈ aeAtlas (Flat.isom 2) (Minkowski 2) N)
    (g : Flat.isom 2) :
    IsAEChart (Flat.isom 2) (Minkowski 2)
      ((e.trans (Homeomorph.smul g).toOpenPartialHomeomorph).trans e'.symm) := by
  set φ := (e.trans (Homeomorph.smul g).toOpenPartialHomeomorph).trans e'.symm with hφ
  have hsrc : ∀ x ∈ φ.source, x ∈ e.source ∧ g • e x ∈ e'.target := fun x hx => by
    rw [hφ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source] at hx
    exact ⟨hx.1.1, hx.2⟩
  have htgt : ∀ y ∈ φ.target, y ∈ e'.source ∧ g⁻¹ • e' y ∈ e.target ∧ φ.symm y = e.symm (g⁻¹ • e' y) :=
    fun y hy => by
      have h1 := hsrc _ (φ.map_target hy)
      have h2 : e'.symm (g • e (φ.symm y)) = y := φ.right_inv hy
      have h3 : e' y = g • e (φ.symm y) := by
        have := e'.right_inv h1.2
        rwa [h2] at this
      refine ⟨h2 ▸ e'.map_target h1.2, ?_, ?_⟩
      · rw [h3, inv_smul_smul]; exact e.map_source h1.1
      · rw [h3, inv_smul_smul, e.left_inv h1.1]
  exact ⟨isRegularOn_flat_smul he he' g φ.open_source (fun x hx => (hsrc x hx).1) fun x hx => ⟨(hsrc x hx).2, rfl⟩,
    isRegularOn_flat_smul he' he g⁻¹ φ.open_target (fun y hy => (htgt y hy).1) fun y hy => (htgt y hy).2⟩

/-- **At a regular point.** -/
theorem exists_chart_of_reg {e : OpenPartialHomeomorph M (Minkowski 2)} {e' : OpenPartialHomeomorph N (Minkowski 2)}
    (he : e ∈ aeAtlas (Flat.isom 2) (Minkowski 2) M) (he' : e' ∈ aeAtlas (Flat.isom 2) (Minkowski 2) N)
    (hψ : IsMorOn (Flat.isom 2) (Minkowski 2) U ψ) (ht : t₁ < t₀) (hb : ∀ t ∈ Ioo t₁ t₀, ContinuousAt b t)
    (hbU : ∀ t ∈ Ioo t₁ t₀, b t ∈ U ∧ b t ∈ e.source ∧ ψ (b t) ∈ e'.source) (hp : p ∈ e.source) (hq : q ∈ e'.source)
    (hbp : Tendsto b (𝓝[<] t₀) (𝓝 p)) (hbq : Tendsto (fun t => ψ (b t)) (𝓝[<] t₀) (𝓝 q)) :
    ∃ χ : OpenPartialHomeomorph M N, IsAEChart (Flat.isom 2) (Minkowski 2) χ ∧ p ∈ χ.source ∧
      ∀ t ∈ Ioo t₁ t₀, ∀ᶠ x in 𝓝 (b t), χ x = ψ x := by
  refine exists_chart_of_act (act := fun g : Flat.isom 2 => Homeomorph.smul g) (isAEChart_flat_smul he he')
    (fun x hx => hψ.continuousAt hx) ht hb hbU hp hq hbp hbq (fun t ht' => ?_) fun t ht' g g' h => ?_
  · obtain ⟨h1, h2, h3⟩ := hbU t ht'
    obtain ⟨χ, hχ, hbχ, hev⟩ := hψ _ h1
    obtain ⟨g, hg⟩ := hχ.regularOn.exists_smul_eq (b t) ⟨hbχ, mem_support.2 ⟨e, he, h2⟩⟩ e he e' he' h2
      (by rwa [← hev.self_of_nhds])
    exact ⟨g, by filter_upwards [hev, hg] with x h4 h5; rw [h4]; exact h5⟩
  · obtain ⟨-, h2, -⟩ := hbU t ht'
    have h3 : ∀ᶠ y in 𝓝 (e (b t)), g • y = g' • y := by
      rw [← e.map_nhds_eq h2]; exact h
    obtain ⟨W, hW, hWo, hbW⟩ := mem_nhds_iff.1 h3
    exact eq_of_smul_eq_smul (α := Minkowski 2)
      (IsRigidAction.smul_eq_of_eqOn hWo ⟨_, hbW⟩ fun y hy => hW hy)

end Along

end SingularRestart

end Causal
