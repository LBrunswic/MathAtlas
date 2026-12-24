import GX.Lorentz.CylindricalRetract
import GX.BBS.CauchyImageClosed

/-!
# BBS § 6.4 and § 7.2, research: a Cauchy surface of a particle structure, rough or not, has sides and is a strict graph, and the surfaces close to it are Cauchy surfaces

Target `T-bbs-s7-slice-pushoff-cauchy` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N69 § 4 (1), (2) and § 5). No ledger label is marked: this is a tool for
`bbsrem:defined_cauchy_surfaces_smooth` (`colI_v1.tex` l.2469–2474), and it adds a clause to the push-offs of
`bbsrem:itemize_spacelike_slice_through` (l.3031–3040). **0 `sorry`**, standard axioms only.

> *(1) Sides and graphs.* Every `z` is in `I⁻(S) ∪ S ∪ I⁺(S)` […] `S` is a strict graph. […] *(2) The
> trap.* `S` has a neighbourhood `O₀` such that a causal curve that is in `(S ∪ I⁺(S)) ∩ O₀` from some time
> on converges in the future. […] every surface `S′` with sides `P′`, `F′`, `P′ ∪ S′ ∪ F′ = M`,
> `S ⊆ S′ ∪ P′`, with `(S ∪ I⁺(S)) ∩ (S′ ∪ P′) ⊆ O₀`, is met by every inextensible causal curve. (N69 § 4)

## Main declarations

`M` is Hausdorff, and second countable in (1) and (2) (in (3) this is proved), `A` a particle structure at
κ = −1, `C` its Causality of record.
* **`GX.CauchyTrap.sides_and_graph`**, part (1): `S` achronal, met exactly once by every inextensible
  causal curve. `I⁻(S) ∪ S ∪ I⁺(S) = M`, `IsSided C S I⁻(S) I⁺(S)`, and in every static chart `S` is a strict
  graph at each of its points (`IsGraphAt`); also `S` is closed and acausal.
* **`GX.CauchyTrap.exists_nhds_isCauchySurface_particle`**, part (2): the neighbourhood `O₀`, for the
  surfaces `S'` on or above `S` and for those on or below.
* **`GX.CauchyTrap.exists_slicePushOff_isCauchySurfaceFor`**, part (3): the statement of
  `GX.SlicePushOffSeq.exists_slicePushOff_of_countable_components`, in any open `O ⊇ S₀`, with the clause that
  `S₋`, `S₊` are Cauchy surfaces of record. `exists_nhds_slab`: the same for any two faces of a slab
  about `S₀` whose closure is in `O₀`, however they were built.
* The same with no structure, for a causally arc-connected, locally static (`IsLocStatic`) Causality, with
  push-up for the first two: `union_eq_univ`,
  `isSided`, `exists_nhds_isCauchySurface`. `exists_isGraphAt_of_isSided`: a surface with sides, Cauchy or
  not, is a strict graph in every static chart.
* The trap. `IsTrap C S F V Q`: a causal curve that is once in `V`, and then stays in `S ∪ F` and off `Q`,
  is extensible. `exists_isTrap` at a point of `S`; `exists_trap_nhds` along `S`, by a locally finite
  family; `isCauchySurface_of_meets`, `isCauchySurfaceFor_of_isSided`: from « meets » to « Cauchy ».
* Limits. `extensible_of_le_past`, `extensible_of_le_future`: a causal curve that begins, or ends, at a
  point `p` is extensible, with no strong causality: it is enough that in each open `N ∋ p` the end of the
  curve is related to `p`. `extensible_of_mem_closedBall`: a curve that stays in a compact ball of a chart.
* Instances. `exists_rough_instance`: `ℝ × HypPlaneCone θ`, `S` the graph of `min(d(·, b), 1)/2`, a Cauchy
  surface through the particle, not compact, with a cone point off the particle, so **not** a space-like
  surface of record (`rough_graph`); in every `O₀ ⊇ S` an `S' ≠ S` with the hypotheses of (2).
  `exists_slicePushOff_isCauchySurfaceFor_instance`: (3) for the level `{t = 0}` of the same spacetime.

## Hypothesis checklist

| the target | here |
|---|---|
| `A` a Hausdorff particle structure at κ = −1 | ✓ `T2Space M`, `A.IsParticleStructure`; ⚠ weakened in `exists_nhds_isCauchySurface`: a causally arc-connected, locally static Causality |
| second countable | ✓ `SecondCountableTopology M`, a visible hypothesis of (1) and (2); in (3) `Countable (ConnectedComponents S₀)`, from which it follows |
| `C` its Causality of record | ✓ any `C` with `C.toPrecausality = A.precausality` |
| `S` closed, acausal | ⚠ weakened: not assumed, both are conclusions of `sides_and_graph` |
| `S` achronal | ✓ `C.IsAchronal S` |
| met exactly once by every inextensible causal curve | ✓ `C.IsCauchySurface S`: exactly one point of `S` is on the curve |
| `S` not assumed space-like | ✓ nothing on the smoothness of `S`, nor of `S'`; `exists_rough_instance` |
| (1) `M = I⁻(S) ∪ S ∪ I⁺(S)`, sides, strict graph in every static chart | ✓ |
| (2) `S'` with sides `P'`, `F'` that fill `M`, `S ⊆ P' ∪ S'`, `(S ∪ I⁺(S)) ∩ (P' ∪ S') ⊆ O₀`; dually | ✓ one `O₀` for both; `S`, `S'` compact or not |
| (3) the push-offs, taken in `O₀`, are Cauchy surfaces of record | ✓ for every `0 < ε ≤ ε₀`; the other clauses unchanged |

## SCOPE (disclosed)

* **(a) Surfaces that cross `S`** are not treated: `S'` is on or above `S`, or on or below it.
* **(b) `O₀` is not uniform**: for a non-compact `S` it may become thin at infinity.
* **(c) The ball of `IsGraphAt`** depends on the surface. A strict graph on a ball fixed before the surface
  is not here.
* **(d) Not here**: that a smooth `S'` exists in `O₀`, and the row: `GX/Lorentz/CauchySmoothing.lean`.
* **(e) `S` achronal is a hypothesis**: only « closed » and « acausal » are derived from « met exactly once ».
* **(f) Instances**: with a rough `S`, only for the surfaces above `S`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports (DEC-33).
-/

noncomputable section

open Set Filter Topology Metric TopologicalSpace

namespace GX.CauchyTrap

open GX.SlicePush GX.SlicePushOff GX.CylindricalCaps

/-! ## 1. A limit at an open end extends the curve -/

section Extend

variable {M : Type*} [TopologicalSpace M] {C : Causal.Causality M} {I : Set ℝ} {c : ℝ → M}

/-- **A causal curve that starts from a point `p` is extensible**, `I` with a least point or not: if
in every open `N ∋ p` the point `p` is before the beginning of the curve, and some `q ≠ p` is before `p`.
No strong causality is asked, at `p` or elsewhere. -/
theorem extensible_of_le_past [T1Space M] (hC : C.CausallyArcConnected) (hcaus : C.IsCausal)
    (hc : C.CausalCurveIn ⊤ I c) {p q : M} (hq : C.le ⊤ q p) (hne : q ≠ p)
    (hle : ∀ N : Opens M, p ∈ N → ∃ s₀ ∈ I, ∀ s ∈ I, s ≤ s₀ → C.le N p (c s)) :
    C.Extensible ⊤ I c := by
  by_cases hl : ∃ a, IsLeast I a
  · obtain ⟨a, ha⟩ := hl
    have hpa : c a = p := by
      by_contra h
      obtain ⟨s₀, hs₀, h1⟩ := hle ⟨{c a}ᶜ, isOpen_compl_singleton⟩ fun h' => h h'.symm
      exact C.le_mem_right (h1 a ha.1 (ha.2 hs₀)) rfl
    refine Causal.Causality.extensible_of_isLeast hC hcaus hc ha fun hJ => hne ?_
    have : q ∈ C.Jminus ⊤ {c a} := by simpa [hpa] using hq
    rw [hJ, hpa] at this
    exact this
  set I' : Set ℝ := Real.arctan '' I with hI'
  set d : ℝ → M := c ∘ Real.tan with hd
  have hdt : ∀ t, d (Real.arctan t) = c t := fun t => by simp [hd, Real.tan_arctan]
  have hsub : I' ⊆ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rintro _ ⟨t, -, rfl⟩; exact Real.arctan_mem_Ioo t
  have hI'o : I'.OrdConnected := isPreconnected_iff_ordConnected.1
    ((isPreconnected_iff_ordConnected.2 hc.ordConnected).image _ Real.continuous_arctan.continuousOn)
  have hd' : C.CausalCurveIn ⊤ I' d := hc.comp (hc.nonempty.image _) hI'o
    (Real.strictMonoOn_tan.mono hsub) (Real.continuousOn_tan_Ioo.mono hsub)
    (by rintro _ ⟨t, ht, rfl⟩; rwa [Real.tan_arctan])
  have hbdd : BddBelow I' := ⟨_, fun t ht => (hsub ht).1.le⟩
  set a := sInf I' with ha
  have haI : ∀ t ∈ I', a < t := fun t ht => (csInf_le hbdd ht).lt_of_ne fun h => hl (by
    obtain ⟨t', ht', rfl⟩ := ht
    refine ⟨t', ht', fun s hs => ?_⟩
    have := csInf_le hbdd (mem_image_of_mem Real.arctan hs)
    rw [h] at this
    exact Real.arctan_strictMono.le_iff_le.1 this)
  have hins : (insert a I').OrdConnected := by
    refine ⟨fun x hx y hy z hz => ?_⟩
    have haz : a ≤ z := (hx.elim (fun h => h.ge) fun h => (haI x h).le).trans hz.1
    rcases haz.eq_or_lt with h | h
    · exact Or.inl h.symm
    obtain ⟨t, ht, htz⟩ := exists_lt_of_csInf_lt hd'.nonempty h
    rcases hy with rfl | hy
    · exact absurd h (not_lt.2 hz.2)
    · exact Or.inr (hI'o.out ht hy ⟨htz.le, hz.2⟩)
  have hle' : ∀ N : Opens M, p ∈ N → ∃ s₀ ∈ I', ∀ s ∈ I', s ≤ s₀ → C.le N p (d s) := by
    intro N hN
    obtain ⟨s₀, hs₀, h1⟩ := hle N hN
    refine ⟨_, mem_image_of_mem _ hs₀, ?_⟩
    rintro _ ⟨t, ht, rfl⟩ h
    rw [hdt]
    exact h1 t ht (Real.arctan_strictMono.le_iff_le.1 h)
  have hle0 : ∀ t ∈ I', C.le ⊤ p (d t) := by
    intro t ht
    obtain ⟨s₀, hs₀, h1⟩ := hle' ⊤ trivial
    rcases le_total t s₀ with h | h
    · exact h1 t ht h
    · exact C.le_trans (h1 s₀ hs₀ le_rfl) (hd'.le_of_le hs₀ ht h)
  set c₀ : ℝ → M := fun t => if t ≤ a then p else d t with hc₀
  have hc₀a : c₀ a = p := by simp [hc₀]
  have hc₀gt : ∀ {t}, a < t → c₀ t = d t := fun h => by simp [hc₀, not_le.2 h]
  have h₀ : C.CausalCurveIn ⊤ (insert a I') c₀ := by
    refine ⟨⟨a, mem_insert a I'⟩, hins, fun s hs s' hs' => ?_⟩
    rcases le_or_gt s s' with hss' | hss'
    swap
    · exact Causal.CurveOn.of_lt hss'
    have hmem : ∀ {σ}, σ ∈ Icc s s' → a < σ → σ ∈ I' := fun hσ h =>
      Causal.Causality.mem_of_insert hins hs' h hσ.2
    refine ⟨fun _ _ => trivial, fun t ht N _ htN => ?_⟩
    have hat : a ≤ t := (hs.elim (fun h => h.ge) fun h => (haI s h).le).trans ht.1
    rcases hat.eq_or_lt with hta | hta
    · rw [← hta, hc₀a] at htN
      obtain ⟨s₀, hs₀, h1⟩ := hle' N htN
      refine ⟨a - 1, s₀, by linarith, hta ▸ haI s₀ hs₀, fun σ hσ σ' hσ' _ h2 h3 => ?_⟩
      have hsa : a ≤ σ := (hs.elim (fun h => h.ge) fun h => (haI s h).le).trans hσ.1
      have hσ'I : σ' ∈ I' := hmem hσ' (hsa.trans_lt h2)
      rw [hc₀gt (hsa.trans_lt h2)]
      rcases hsa.eq_or_lt with h | h
      · rw [← h, hc₀a]; exact h1 σ' hσ'I h3.le
      · rw [hc₀gt h]
        have hσI := hmem hσ h
        have : C.CausalCurveOn N d σ σ' := (hd'.curve σ hσI σ' hσ'I).restrict le_rfl le_rfl le_top
          fun u hu => C.le_mem_right (h1 u (hI'o.out hσI hσ'I hu) (hu.2.trans h3.le))
        exact this.le_of_le le_rfl h2.le le_rfl
    · have htI := hmem ht hta
      have hs'I : s' ∈ I' := hmem ⟨hss', le_rfl⟩ (hta.trans_le ht.2)
      obtain ⟨ε, hε, hεt⟩ := exists_lt_of_csInf_lt hd'.nonempty hta
      rw [hc₀gt hta] at htN
      obtain ⟨l, u, hl', hu, hrel⟩ := (hd'.curve ε hε s' hs'I).rel t ⟨hεt.le, ht.2⟩ N le_top htN
      refine ⟨max l ε, u, max_lt hl' hεt, hu, fun σ hσ σ' hσ' h1 h2 h3 => ?_⟩
      have hεσ : ε < σ := (le_max_right _ _).trans_lt h1
      rw [hc₀gt ((haI ε hε).trans hεσ), hc₀gt ((haI ε hε).trans (hεσ.trans h2))]
      exact hrel σ ⟨hεσ.le, hσ.2⟩ σ' ⟨(hεσ.trans h2).le, hσ'.2⟩ ((le_max_left _ _).trans_lt h1) h2 h3
  have hleast : IsLeast (insert a I') a := ⟨mem_insert a I', fun t ht =>
    ht.elim (fun h => h.ge) fun h => (haI t h).le⟩
  obtain ⟨c', hc', heq, h0⟩ := Causal.Causality.exists_prepend hC h₀ hleast (q := q) (by rwa [hc₀a])
  have hcI : ∀ t ∈ I', c' t = d t := fun t ht => by
    rw [heq t (mem_insert_of_mem a ht), hc₀gt (haI t ht)]
  have hext : C.Extensible ⊤ I' d :=
    ⟨_, c', hc', ⟨id, strictMonoOn_id, fun t ht => Or.inr (mem_insert_of_mem a ht), by
      rw [image_id]; exact hI'o, hcI⟩, ⟨a - 1, Or.inl ⟨le_rfl, by linarith⟩, fun t ht hqt => by
        rw [h0] at hqt
        subst hqt
        exact hne (hcaus hq (hle0 t ht))⟩⟩
  exact hext.of_comp (ψ := Real.arctan) (Real.arctan_strictMono.strictMonoOn _)
    (mapsTo_image _ _) (surjOn_image _ _) fun t _ => hdt t

/-- **A causal curve that ends at a point `p` is extensible**: the same at the future end. -/
theorem extensible_of_le_future [T1Space M] (hC : C.CausallyArcConnected) (hcaus : C.IsCausal)
    (hc : C.CausalCurveIn ⊤ I c) {p q : M} (hq : C.le ⊤ p q) (hne : q ≠ p)
    (hle : ∀ N : Opens M, p ∈ N → ∃ s₀ ∈ I, ∀ s ∈ I, s₀ ≤ s → C.le N (c s) p) :
    C.Extensible ⊤ I c := by
  refine Causal.Causality.Extensible.of_dual_reverse (extensible_of_le_past (C := C.dual)
    (Causal.Causality.dual_causallyArcConnectedOn.2 hC) (Causal.Causality.dual_isCausal.2 hcaus)
    hc.reverse hq hne fun N hN => ?_)
  obtain ⟨s₀, hs₀, h⟩ := hle N hN
  exact ⟨-s₀, by simpa using hs₀, fun s hs hss => h (-s) hs (by linarith)⟩

end Extend

/-! ## 2. The sides of a Cauchy surface, rough or not -/

section Sides

variable {M : Type*} [TopologicalSpace M] {C : Causal.Causality M} {S : Set M}

/-- **`C` is locally static**: every point is in a chart onto an open set of a static spacetime
`ℝ × X`, `X` a locally compact geodesic space, which carries `C` to the static Causality. -/
def IsLocStatic (C : Causal.Causality M) : Prop :=
  ∀ x : M, ∃ (X : Type) (_ : MetricSpace X) (_ : Causal.GeodesicSpace X) (_ : LocallyCompactSpace X)
    (e : OpenPartialHomeomorph M (ℝ × X)), x ∈ e.source ∧
      Causal.ChartIso C (Causal.staticCausality X) e

theorem IsLocStatic.dual (h : IsLocStatic C) : IsLocStatic C.dual := fun x => by
  obtain ⟨X, i1, i2, i3, e, hx, he⟩ := h x
  exact ⟨X, i1, i2, i3, flipChart e, by rwa [flipChart_source], chartIso_flipChart he⟩

/-- The points just above and just below a point, in a static chart. -/
theorem tendsto_vertical {X : Type} [MetricSpace X] [Causal.GeodesicSpace X]
    {e : OpenPartialHomeomorph M (ℝ × X)} (he : Causal.ChartIso C (Causal.staticCausality X) e)
    {x : M} (hx : x ∈ e.source) :
    Tendsto (fun s : ℝ => e.symm ((e x).1 + s, (e x).2)) (𝓝[>] 0) (𝓝 x) ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), C.lt ⊤ x (e.symm ((e x).1 + s, (e x).2)) ∧
        e.symm ((e x).1 + s, (e x).2) ≠ x := by
  have hcont : Continuous fun s : ℝ => ((e x).1 + s, (e x).2) := by fun_prop
  have h0 := hcont.tendsto 0
  simp only [add_zero] at h0
  refine ⟨?_, ?_⟩
  · have h2 := e.continuousAt_symm (e.map_source hx)
    rw [ContinuousAt, e.left_inv hx] at h2
    exact h2.comp (h0.mono_left nhdsWithin_le_nhds)
  · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hx)
    filter_upwards [Ioo_mem_nhdsGT hε] with s hs
    have ht : ∀ τ ∈ Icc (e x).1 ((e x).1 + s), (τ, (e x).2) ∈ e.target := fun τ hτ => hb (by
      rw [mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, abs_of_nonneg (by linarith [hτ.1])]
      exact max_lt (by linarith [hτ.2, hs.2]) hε)
    have := lt_vertical he (e x).2 (t₀ := (e x).1) (t₁ := (e x).1 + s) (by linarith [hs.1]) ht
    rw [show ((e x).1, (e x).2) = e x from rfl, e.left_inv hx] at this
    refine ⟨this, fun h => ?_⟩
    have h1 := congrArg Prod.fst (congrArg e h)
    rw [e.right_inv (ht _ ⟨by linarith [hs.1], le_rfl⟩)] at h1
    simp only at h1
    linarith [hs.1]

theorem IsLocStatic.mem_closure (h : IsLocStatic C) {x : M} (hx : x ∈ S) :
    x ∈ closure (C.Iplus ⊤ S) := by
  obtain ⟨X, _, _, _, e, hxe, he⟩ := h x
  obtain ⟨h1, h2⟩ := tendsto_vertical he hxe
  exact mem_closure_of_tendsto h1 (h2.mono fun s hs => ⟨x, hx, hs.1⟩)

theorem IsLocStatic.exists_lt (h : IsLocStatic C) (x : M) : ∃ y, C.lt ⊤ x y := by
  obtain ⟨X, _, _, _, e, hxe, he⟩ := h x
  obtain ⟨s, hs⟩ := (tendsto_vertical he hxe).2.exists
  exact ⟨_, hs.1⟩

/-- **The past, the surface and the future fill `M`**: `M` T1 and second countable, `S` met exactly
once by every inextensible causal curve. A time-like curve through `z`, extended, meets `S`. -/
theorem union_eq_univ [T1Space M] [SecondCountableTopology M] (hC : C.CausallyArcConnected)
    (hP : C.PushUp) (hl : IsLocStatic C) (hS : C.IsCauchySurface S) :
    C.Iminus ⊤ S ∪ S ∪ C.Iplus ⊤ S = univ := by
  refine eq_univ_of_forall fun z => ?_
  obtain ⟨z₂, hz₂⟩ := hl.exists_lt z
  obtain ⟨z₀, hz₀⟩ := hl.dual.exists_lt z
  change C.lt ⊤ z₀ z at hz₀
  obtain ⟨c₁, hc₁, h10, h11⟩ := (hC ⊤ le_rfl z₀ z).2.1 hz₀
  obtain ⟨c₂, hc₂, h20, h21⟩ := (hC ⊤ le_rfl z z₂).2.1 hz₂
  have h2 : C.ChronalCurveOn ⊤ (fun t => c₂ (t - 1)) 1 2 := by
    have h3 : C.ChronalCurveOn ⊤ c₂ ((1 : ℝ) - 1) (2 - 1) := by
      rw [sub_self]; convert hc₂ using 1; norm_num
    exact h3.comp_strictMonoOn (ψ := fun t : ℝ => t - 1) (fun a _ b _ hab => by simpa using hab)
      (by fun_prop)
  have h3 := hc₁.concat C.isRelFamily_lt h2 zero_le_one one_le_two (by simp [h11, h20])
  set d : ℝ → M := fun t => if t ≤ 1 then c₁ t else c₂ (t - 1) with hd
  have d0 : d 0 = z₀ := by simp [hd, h10]
  have d1 : d 1 = z := by simp [hd, h11]
  have d2 : d 2 = z₂ := by
    rw [hd]; simp only
    rw [if_neg (by norm_num), show (2 : ℝ) - 1 = 1 by norm_num, h21]
  have h3' : C.ChronalCurveOn ⊤ d 0 2 := h3
  have hin : C.CausalCurveIn ⊤ (Icc 0 2) d := ⟨⟨0, by norm_num⟩, ordConnected_Icc, fun a ha b hb =>
    h3'.causalCurveOn.restrict ha.1 hb.2 le_rfl fun _ _ => trivial⟩
  obtain ⟨J, γ, φ, hγ, hmono, hmaps, hoc, heq⟩ := exists_inextensible_monotone_of_t1_secondCountable hin
  obtain ⟨_, ⟨⟨u, hu, rfl⟩, huS⟩, -⟩ := hS J γ hγ
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 2 := by norm_num
  have m2 : (2 : ℝ) ∈ Icc (0 : ℝ) 2 := by norm_num
  rcases le_total u (φ 0) with h | h
  · have := hγ.1.le_of_le hu (hmaps m0) h
    rw [heq 0 m0, d0] at this
    exact Or.inr ⟨_, huS, hP.lt_of_le_of_lt this hz₀⟩
  rcases le_total (φ 2) u with h' | h'
  · have := hγ.1.le_of_le (hmaps m2) hu h'
    rw [heq 2 m2, d2] at this
    exact Or.inl (Or.inl ⟨_, huS, hP.lt_of_lt_of_le hz₂ this⟩)
  obtain ⟨v, hv, rfl⟩ := hoc.out (mem_image_of_mem φ m0) (mem_image_of_mem φ m2) ⟨h, h'⟩
  rw [heq v hv] at huS
  rcases lt_trichotomy v 1 with hv1 | rfl | hv1
  · exact Or.inr ⟨_, huS, d1 ▸ h3'.lt_of_lt hv.1 hv1 one_le_two⟩
  · exact Or.inl (Or.inr (d1 ▸ huS))
  · exact Or.inl (Or.inl ⟨_, huS, d1 ▸ h3'.lt_of_lt zero_le_one hv1 hv.2⟩)

/-- **The sides of a Cauchy surface**, for a locally static Causality with the push-up property: `S`
is achronal and met exactly once by every inextensible causal curve; nothing on its smoothness. -/
theorem isSided [T1Space M] [SecondCountableTopology M] (hC : C.CausallyArcConnected)
    (hP : C.PushUp) (hl : IsLocStatic C) (hS : C.IsCauchySurface S) (hach : C.IsAchronal S) :
    IsSided C S (C.Iminus ⊤ S) (C.Iplus ⊤ S) := by
  have hu := union_eq_univ hC hP hl hS
  have hac : C.IsAcausal S := hS.isAcausal_of_t1_secondCountable hC
  have hu' : C.dual.Iminus ⊤ S ∪ S ∪ C.dual.Iplus ⊤ S = univ := by
    rw [← hu]; ext z; simp only [mem_union]
    show (z ∈ C.Iplus ⊤ S ∨ z ∈ S) ∨ z ∈ C.Iminus ⊤ S ↔ _
    tauto
  refine ⟨C.isOpen_Iminus, C.isOpen_Iplus, hu ▸ isOpen_univ, ?_, ?_, ?_,
    fun x hx => hl.dual.mem_closure hx, fun x hx => hl.mem_closure hx,
    fun a b hab ha => future_clause hC hP hac hach (hu ▸ isOpen_univ) hab ha, fun a b hab hb => ?_⟩
  · exact disjoint_left.2 fun z ⟨s, hs, hzs⟩ hz => hach z hz s hs hzs
  · exact disjoint_left.2 fun z hz ⟨s, hs, hsz⟩ => hach s hs z hz hsz
  · exact disjoint_left.2 fun z ⟨s, hs, hzs⟩ ⟨s', hs', hsz⟩ => hach s' hs' s hs (C.lt_trans hsz hzs)
  · exact future_clause (C := C.dual) (Causal.Causality.dual_causallyArcConnectedOn.2 hC)
      (Causal.Causality.dual_pushUp.2 hP) (fun x hx y hy h => (hac y hy x hx h).symm)
      (fun x hx y hy h => hach y hy x hx h) (hu' ▸ isOpen_univ) hab hb

/-- A spacetime with a sided Cauchy surface is causal. -/
theorem isCausal_of_isSided [T2Space M] (hC : C.CausallyArcConnected) (hS : C.IsCauchySurface S)
    {P F : Set M} (hs : IsSided C S P F) : C.IsCausal :=
  GX.CylindricalRetract.isCausal_of_isCauchySurface hC hS fun s hsS z h1 h2 => by
    rcases hs.future s z h1 (Or.inl hsS) with h | h
    · exact h
    rcases hs.future z s h2 (Or.inr h) with h' | h'
    · exact h'.symm
    · exact absurd h' (disjoint_left.1 hs.disjoint_future hsS)

end Sides

/-! ## 3. A sided surface is a strict graph in every static chart -/

section Graph

variable {M : Type*} [TopologicalSpace M] {C : Causal.Causality M} {S P F : Set M}
  {X : Type} [MetricSpace X] [Causal.GeodesicSpace X] {e : OpenPartialHomeomorph M (ℝ × X)} {x : M}

omit [Causal.GeodesicSpace X] in
/-- A point of a ball of the target, read in the two coordinates. -/
theorem mem_ball_prod {p c : ℝ × X} {r : ℝ} :
    p ∈ ball c r ↔ |p.1 - c.1| < r ∧ dist p.2 c.2 < r := by
  rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq]

/-- **The causal relations read in a chart**, between two points `p`, `q` with `d(p.2, q.2) ≤ q.1 − p.1`
(`<`), the ball of radius `δ > q.1 − p.1` about `p` being in the target and its preimage in `N`. -/
theorem rel_of_ball (he : Causal.ChartIso C (Causal.staticCausality X) e) {N : Opens M} {p q : ℝ × X}
    {δ : ℝ} (hb : ball p δ ⊆ e.target) (hN : ∀ z ∈ ball p δ, e.symm z ∈ N) (hδ : q.1 - p.1 < δ) :
    (dist p.2 q.2 ≤ q.1 - p.1 → C.le N (e.symm p) (e.symm q)) ∧
      (dist p.2 q.2 < q.1 - p.1 → C.lt N (e.symm p) (e.symm q)) := by
  set N' : Opens M := N ⊓ Causal.chartSource e with hN'
  have himg : ∀ z, dist z p < δ → z ∈ (Causal.chartImage e N' : Set (ℝ × X)) := fun z hz =>
    ⟨e.symm z, ⟨e.map_target (hb hz), hN z hz, e.map_target (hb hz)⟩, e.right_inv (hb hz)⟩
  have hmem : ∀ z, dist z p < δ → e.symm z ∈ N' := fun z hz => ⟨hN z hz, e.map_target (hb hz)⟩
  have hq : dist p.2 q.2 ≤ q.1 - p.1 → dist q p < δ := fun h => by
    have h0 : 0 ≤ q.1 - p.1 := dist_nonneg.trans h
    rw [Prod.dist_eq, Real.dist_eq, abs_of_nonneg h0, dist_comm]
    exact max_lt hδ (h.trans_lt hδ)
  have hp : dist p.2 q.2 ≤ q.1 - p.1 → dist p p < δ := fun h => by
    rw [dist_self]; exact (dist_nonneg.trans h).trans_lt hδ
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine C.le_mono (inf_le_left : N' ≤ N) ((he N' inf_le_right _ (hmem p (hp h)) _
      (hmem q (hq h))).1.2 ?_)
    rw [e.right_inv (hb (hp h)), e.right_inv (hb (hq h)), Causal.staticCausality.le_iff]
    exact Causal.staticLe_of_ball himg (dist_nonneg.trans h |> sub_nonneg.1) h hδ
  · refine C.lt_mono (inf_le_left : N' ≤ N) ((he N' inf_le_right _ (hmem p (hp h.le)) _
      (hmem q (hq h.le))).2.2 ?_)
    rw [e.right_inv (hb (hp h.le)), e.right_inv (hb (hq h.le)), Causal.staticCausality.lt_iff]
    exact Causal.staticLt_of_ball himg h hδ

/-- **A sided surface is a strict graph at each of its points, in every static chart**: `S` may be
rough. -/
theorem exists_isGraphAt_of_isSided (hs : IsSided C S P F)
    (he : Causal.ChartIso C (Causal.staticCausality X) e) (hx : x ∈ e.source) (hxS : x ∈ S) :
    ∃ f ρ, IsGraphAt e S x f ρ := by
  -- a ball of radius `3r` in the target, sent into the union of `S` and its sides
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (e.isOpen_inter_preimage_symm hs.isOpen_union) (e x)
    ⟨e.map_source hx, by rw [mem_preimage, e.left_inv hx]; exact Or.inl (Or.inr hxS)⟩
  set c := e x with hc
  obtain ⟨r, hr, hrε⟩ : ∃ r, 0 < r ∧ 3 * r = ε := ⟨ε / 3, by linarith, by ring⟩
  have h3 : ∀ {p : ℝ × X}, |p.1 - c.1| < 3 * r → dist p.2 c.2 < 3 * r → p ∈ e.target ∧
      e.symm p ∈ P ∪ S ∪ F := fun h h' => hball (hrε ▸ mem_ball_prod.2 ⟨h, h'⟩)
  -- the relations between two points of the ball of radius `r`
  have hrel : ∀ p ∈ ball c r, ∀ q ∈ ball c r,
      (dist p.2 q.2 ≤ q.1 - p.1 → C.le ⊤ (e.symm p) (e.symm q)) ∧
        (dist p.2 q.2 < q.1 - p.1 → C.lt ⊤ (e.symm p) (e.symm q)) := by
    intro p hp q hq
    have hp' := mem_ball_prod.1 hp
    have hq' := mem_ball_prod.1 hq
    refine rel_of_ball he (δ := 2 * r) (fun z hz => (hball ?_).1) (fun _ _ => trivial) ?_
    · have := dist_triangle z p c
      rw [mem_ball] at hz hp ⊢; linarith
    · linarith [(abs_lt.1 hp'.1).1, (abs_lt.1 hq'.1).2]
  have hsub : ball c r ⊆ e.target := fun p hp => (hball (ball_subset_ball (by linarith) hp)).1
  have hcb : c ∈ ball c r := mem_ball_self hr
  have hcx : e.symm c = x := e.left_inv hx
  have hlo : ∀ y ∈ ball c.2 r, (c.1 - (r + dist y c.2) / 2, y) ∈ ball c r ∧
      e.symm (c.1 - (r + dist y c.2) / 2, y) ∈ P := by
    intro y hy
    have h0 := dist_nonneg (x := y) (y := c.2)
    rw [mem_ball] at hy
    have hb : (c.1 - (r + dist y c.2) / 2, y) ∈ ball c r := mem_ball_prod.2
      ⟨by simp only [sub_sub_cancel_left, abs_neg]; rw [abs_of_pos (by linarith)]; linarith, hy⟩
    refine ⟨hb, hs.mem_past_of_lt (b := x) ?_ (Or.inl hxS)⟩
    rw [← hcx]
    exact (hrel _ hb c hcb).2 (by simp only; linarith)
  have hhi : ∀ y ∈ ball c.2 r, (c.1 + (r + dist y c.2) / 2, y) ∈ ball c r ∧
      e.symm (c.1 + (r + dist y c.2) / 2, y) ∈ F := by
    intro y hy
    have h0 := dist_nonneg (x := y) (y := c.2)
    rw [mem_ball] at hy
    have hb : (c.1 + (r + dist y c.2) / 2, y) ∈ ball c r := mem_ball_prod.2
      ⟨by simp only [add_sub_cancel_left]; rw [abs_of_pos (by linarith)]; linarith, hy⟩
    refine ⟨hb, hs.mem_future_of_lt (a := x) ?_ (Or.inl hxS)⟩
    rw [← hcx]
    exact (hrel c hcb _ hb).2 (by simp only; rw [dist_comm]; linarith)
  -- each short vertical line crosses `S`
  have hex : ∀ y ∈ ball c.2 r, ∃ t, (t, y) ∈ ball c r ∧ e.symm (t, y) ∈ S := by
    intro y hy
    obtain ⟨b1, p1⟩ := hlo y hy
    obtain ⟨b2, p2⟩ := hhi y hy
    have hle : c.1 - (r + dist y c.2) / 2 ≤ c.1 + (r + dist y c.2) / 2 := by
      linarith [dist_nonneg (x := y) (y := c.2)]
    have hb := fun t (ht : t ∈ Icc (c.1 - (r + dist y c.2) / 2) (c.1 + (r + dist y c.2) / 2)) =>
      mem_ball_of_between b1 b2 ht
    have hcont : ContinuousOn (fun t => e.symm (t, y))
        (Icc (c.1 - (r + dist y c.2) / 2) (c.1 + (r + dist y c.2) / 2)) :=
      e.continuousOn_symm.comp (by fun_prop) fun t h => hsub (hb t h)
    by_contra hno
    push Not at hno
    obtain ⟨_, ⟨t, -, rfl⟩, h1, h2⟩ := (isPreconnected_Icc.image _ hcont) P F hs.isOpen_past
      hs.isOpen_future (by
        rintro _ ⟨t, h, rfl⟩
        rcases (hball (ball_subset_ball (by linarith) (hb t h))).2 with (h' | h') | h'
        · exact Or.inl h'
        · exact absurd h' (hno t (hb t h))
        · exact Or.inr h')
      ⟨_, ⟨_, ⟨le_rfl, hle⟩, rfl⟩, p1⟩ ⟨_, ⟨_, ⟨hle, le_rfl⟩, rfl⟩, p2⟩
    exact disjoint_left.1 hs.disjoint h1 h2
  choose! f hfb hfS using hex
  have key : ∀ p ∈ ball c r, ∀ q ∈ ball c r, e.symm p ∈ S → e.symm q ∈ S → p ≠ q →
      q.1 - p.1 < dist p.2 q.2 := by
    intro p hp q hq hpS hqS hne
    by_contra hcon
    have h := hs.isAcausal _ hpS _ hqS ((hrel p hp q hq).1 (not_lt.1 hcon))
    exact hne (e.symm.injOn (hsub hp) (hsub hq) h)
  refine ⟨f, r, hr, hsub, fun p hp => ⟨fun h => ?_, fun h => ?_⟩, fun y hy y' hy' hne => ?_⟩
  · have hy : p.2 ∈ ball c.2 r := (mem_ball_prod.1 hp).2
    by_contra hne
    have hne' : p ≠ (f p.2, p.2) := fun h' => hne (congrArg Prod.fst h')
    have h1 := key p hp _ (hfb _ hy) h (hfS _ hy) hne'
    have h2 := key _ (hfb _ hy) p hp (hfS _ hy) h hne'.symm
    simp only [dist_self] at h1 h2
    linarith
  · have := hfS _ (mem_ball_prod.1 hp).2
    rwa [← h] at this
  · have hne' : ((f y, y) : ℝ × X) ≠ (f y', y') := fun h' => hne (congrArg Prod.snd h')
    have h1 := key _ (hfb y hy) _ (hfb y' hy') (hfS y hy) (hfS y' hy') hne'
    have h2 := key _ (hfb y' hy') _ (hfb y hy) (hfS y' hy') (hfS y hy) hne'.symm
    simp only at h1 h2
    rw [dist_comm] at h2
    exact abs_lt.2 ⟨by linarith, by linarith⟩

end Graph

/-! ## 4. The trap at one point -/

section Trap

variable {M : Type*} [TopologicalSpace M] {C : Causal.Causality M} {S P F : Set M}

/-- **A trap**: a causal curve that at some time is in `V`, and from then on is in `S ∪ F` and off `Q`,
is extensible. -/
def IsTrap (C : Causal.Causality M) (S F V Q : Set M) : Prop :=
  ∀ (I : Set ℝ) (c : ℝ → M), C.CausalCurveIn ⊤ I c → ∀ s₁ ∈ I, c s₁ ∈ V →
    (∀ s ∈ I, s₁ ≤ s → c s ∈ S ∪ F ∧ c s ∉ Q) → C.Extensible ⊤ I c

variable {X : Type} [MetricSpace X] {f : X → ℝ} {a : X} {ρ : ℝ}

/-- The room of a strict graph: over a compact ball, two points at distance `≥ r` have
`f y' − f y + η ≤ d(y, y')` for some `η > 0`. -/
theorem exists_room (hf : IsStrictOn f a ρ) {R r : ℝ} (hR : R < ρ) (hK : IsCompact (closedBall a R))
    (hr : 0 < r) : ∃ η, 0 < η ∧ η ≤ r ∧ ∀ y ∈ closedBall a R, ∀ y' ∈ closedBall a R, r ≤ dist y y' →
      f y' - f y + η ≤ dist y y' := by
  have hsub : closedBall a R ⊆ ball a ρ := closedBall_subset_ball hR
  have hfc := hf.continuousOn.mono hsub
  have hKc : IsCompact ((closedBall a R ×ˢ closedBall a R) ∩ {q : X × X | r ≤ dist q.1 q.2}) :=
    (hK.prod hK).inter_right (isClosed_le continuous_const (by fun_prop))
  have hgc : ContinuousOn (fun q : X × X => dist q.1 q.2 - (f q.2 - f q.1))
      ((closedBall a R ×ˢ closedBall a R) ∩ {q : X × X | r ≤ dist q.1 q.2}) := by
    refine (by fun_prop : Continuous fun q : X × X => dist q.1 q.2).continuousOn.sub
      ((hfc.comp continuousOn_snd fun q hq => hq.1.2).sub
        (hfc.comp continuousOn_fst fun q hq => hq.1.1))
  rcases ((closedBall a R ×ˢ closedBall a R) ∩ {q : X × X | r ≤ dist q.1 q.2}).eq_empty_or_nonempty
    with h | h
  · exact ⟨r, hr, le_rfl, fun y hy y' hy' hd => by
      have h1 : (y, y') ∈ (closedBall a R ×ˢ closedBall a R) ∩ {q : X × X | r ≤ dist q.1 q.2} :=
        ⟨⟨hy, hy'⟩, hd⟩
      rw [h] at h1; exact absurd h1 (notMem_empty _)⟩
  obtain ⟨q, hq, hmin⟩ := hKc.exists_isMinOn h hgc
  have hpos : 0 < dist q.1 q.2 - (f q.2 - f q.1) := by
    have hne : q.1 ≠ q.2 := fun e => by
      have : r ≤ dist q.1 q.2 := hq.2
      rw [e, dist_self] at this; linarith
    have := (abs_lt.1 (hf _ (hsub hq.1.1) _ (hsub hq.1.2) hne)).1
    linarith
  refine ⟨min r (dist q.1 q.2 - (f q.2 - f q.1)), lt_min hr hpos, min_le_left _ _,
    fun y hy y' hy' hd => ?_⟩
  have h1 : dist q.1 q.2 - (f q.2 - f q.1) ≤ dist y y' - (f y' - f y) :=
    hmin (show (y, y') ∈ _ from ⟨⟨hy, hy'⟩, hd⟩)
  linarith [min_le_right r (dist q.1 q.2 - (f q.2 - f q.1))]

variable [Causal.GeodesicSpace X] {e : OpenPartialHomeomorph M (ℝ × X)} {x : M}

/-- **A causal curve that stays, from a time on, in a compact ball of a chart is extensible.** It
converges, since `d(y, y') ≤ t' − t` along it, and the vertical segment above the limit continues it. -/
theorem extensible_of_mem_closedBall [T1Space M] (hC : C.CausallyArcConnected) (hcaus : C.IsCausal)
    (he : Causal.ChartIso C (Causal.staticCausality X) e) {c₀ : ℝ × X} {R R' : ℝ} (hRR : R < R')
    (hK : IsCompact (closedBall c₀ R)) (ht : ball c₀ R' ⊆ e.target) {I : Set ℝ} {c : ℝ → M}
    (hc : C.CausalCurveIn ⊤ I c) {s₁ : ℝ} (hs₁ : s₁ ∈ I)
    (hmem : ∀ s ∈ I, s₁ ≤ s → c s ∈ e.source ∧ e (c s) ∈ closedBall c₀ R) :
    C.Extensible ⊤ I c := by
  have hsub : closedBall c₀ R ⊆ e.target := (closedBall_subset_ball hRR).trans ht
  -- along the curve the distance is at most the time
  have hlip : ∀ s ∈ I, ∀ s' ∈ I, s₁ ≤ s → s ≤ s' →
      dist (e (c s)).2 (e (c s')).2 ≤ (e (c s')).1 - (e (c s)).1 := by
    intro s hs s' hs' h1 h2
    have h3 : C.CausalCurveOn (Causal.chartSource e) c s s' := (hc.curve s hs s' hs').restrict le_rfl
      le_rfl le_top fun u hu => (hmem u (hc.ordConnected.out hs hs' hu) (h1.trans hu.1)).1
    have h4 := h3.le_of_le le_rfl h2 le_rfl
    exact Causal.staticLe.dist_le ((he _ le_rfl _ (C.le_mem_left h4) _ (C.le_mem_right h4)).1.1 h4)
  set T : Set ℝ := (fun s => (e (c s)).1) '' (I ∩ Ici s₁) with hT
  have hTne : T.Nonempty := ⟨_, mem_image_of_mem _ ⟨hs₁, self_mem_Ici⟩⟩
  have hTb : BddAbove T := ⟨c₀.1 + R, by
    rintro _ ⟨s, hs, rfl⟩
    have := (hmem s hs.1 hs.2).2
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, abs_le] at this
    simp only
    linarith [this.1.2]⟩
  set τ := sSup T with hτ
  have hle : ∀ s ∈ I, s₁ ≤ s → (e (c s)).1 ≤ τ := fun s hs h => le_csSup hTb (mem_image_of_mem _ ⟨hs, h⟩)
  -- a point after all of the end of the curve
  let K : (I ∩ Ici s₁ : Set ℝ) → Set (ℝ × X) := fun s =>
    closedBall c₀ R ∩ {p | dist (e (c s)).2 p.2 ≤ p.1 - (e (c s)).1 ∧ p.1 ≤ τ}
  have hKcl : ∀ s, IsClosed (K s) := fun s => by
    refine isClosed_closedBall.inter (IsClosed.inter ?_ ?_)
    · exact isClosed_le (continuous_const.dist continuous_snd) (continuous_fst.sub continuous_const)
    · exact isClosed_le continuous_fst continuous_const
  haveI : Nonempty (I ∩ Ici s₁ : Set ℝ) := ⟨⟨s₁, hs₁, self_mem_Ici⟩⟩
  have hanti : ∀ s s' : (I ∩ Ici s₁ : Set ℝ), s ≤ s' → K s' ⊆ K s := fun s s' hss p hp =>
    ⟨hp.1, by
      have := hlip s s.2.1 s' s'.2.1 s.2.2 hss
      have := dist_triangle (e (c s)).2 (e (c s')).2 p.2
      linarith [hp.2.1], hp.2.2⟩
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K
    (fun s s' => (le_total s s').elim (fun h => ⟨s', hanti _ _ h, Subset.rfl⟩)
      fun h => ⟨s, Subset.rfl, hanti _ _ h⟩)
    (fun s => ⟨e (c s), (hmem s s.2.1 s.2.2).2, by simp, hle s s.2.1 s.2.2⟩)
    (fun s => hK.of_isClosed_subset (hKcl s) inter_subset_left) hKcl
  have hp' : ∀ s ∈ I, s₁ ≤ s → p ∈ closedBall c₀ R ∧ dist (e (c s)).2 p.2 ≤ p.1 - (e (c s)).1 ∧
      p.1 ≤ τ := fun s hs h => mem_iInter.1 hp ⟨s, hs, h⟩
  have hpB := (hp' s₁ hs₁ le_rfl).1
  have hpt : p ∈ e.target := hsub hpB
  have hpτ : p.1 = τ := le_antisymm (hp' s₁ hs₁ le_rfl).2.2 (csSup_le hTne (by
    rintro _ ⟨s, hs, rfl⟩
    have := (hp' s hs.1 hs.2).2.1
    have := dist_nonneg (x := (e (c s)).2) (y := p.2)
    simp only; linarith))
  -- the vertical segment above the limit
  obtain ⟨-, hup⟩ := tendsto_vertical he (e.map_target hpt)
  obtain ⟨σ, hσ⟩ := hup.exists
  set q := e.symm ((e (e.symm p)).1 + σ, (e (e.symm p)).2)
  refine extensible_of_le_future hC hcaus hc (p := e.symm p) (q := q) (C.le_of_lt hσ.1) hσ.2
    fun N hN => ?_
  -- the curve is before the limit in small open sets
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (e.isOpen_inter_preimage_symm N.isOpen) p ⟨hpt, hN⟩
  obtain ⟨_, ⟨s₀, hs₀, rfl⟩, h0⟩ := exists_lt_of_lt_csSup hTne (show τ - δ / 2 < τ by linarith)
  refine ⟨s₀, hs₀.1, fun s hs hss => ?_⟩
  have h1 : s₁ ≤ s := le_trans hs₀.2 hss
  have h2 := (hp' s hs h1).2.1
  have h3 := hlip s₀ hs₀.1 s hs hs₀.2 hss
  have h4 := dist_nonneg (x := (e (c s₀)).2) (y := (e (c s)).2)
  simp only at h0
  have h5 : p.1 - (e (c s)).1 < δ / 2 := by linarith
  have hin : ball (e (c s)) (δ / 2) ⊆ ball p δ := fun z hz => by
    have hd : dist (e (c s)) p < δ / 2 := by
      rw [Prod.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (dist_nonneg.trans h2)]
      exact max_lt h5 (h2.trans_lt h5)
    have := dist_triangle z (e (c s)) p
    rw [mem_ball] at hz ⊢; linarith
  have := (rel_of_ball he (N := N) (fun z hz => (hb (hin hz)).1) (fun z hz => (hb (hin hz)).2) h5).1 h2
  rwa [e.left_inv (hmem s hs h1).1] at this

/-- **The trap at a point of `S`** (N69 § 4 (2)). `S` has sides and is the graph of a strict `f` near `x`
in a static chart; `U` is a neighbourhood of `x`. There are an open `V ∋ x` and a closed `Q`, disjoint
from `S`, both in `U`, that make a trap: starting in `V`, the curve would have to climb by more than the
height at which `Q` begins before it reaches the wall of the chart ball. -/
theorem exists_isTrap [T2Space M] (hC : C.CausallyArcConnected) (hcaus : C.IsCausal)
    [LocallyCompactSpace X] (he : Causal.ChartIso C (Causal.staticCausality X) e)
    (hx : x ∈ e.source) (hxS : x ∈ S) (hg : IsGraphAt e S x f ρ) (hs : IsSided C S P F) {U : Set M}
    (hU : U ∈ 𝓝 x) :
    ∃ V Q, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsClosed Q ∧ Q ⊆ U ∧ Disjoint Q S ∧ IsTrap C S F V Q := by
  have hstr := isStrictOn_of_isGraphAt hg
  have hfa := fst_eq hg hx hxS
  obtain ⟨hρ, hρt, hgr, -⟩ := hg
  set a := (e x).2 with ha
  -- the radius `4r`
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 (show e.symm ⁻¹' U ∈ 𝓝 (e x) from
    (e.continuousAt_symm (e.map_source hx)).preimage_mem_nhds (by rwa [e.left_inv hx]))
  obtain ⟨R₀, hR₀, hK₀⟩ := Metric.exists_isCompact_closedBall (e x)
  obtain ⟨r, hr, h1, h2, h3⟩ : ∃ r, 0 < r ∧ 4 * r < ρ ∧ 4 * r < ε ∧ 4 * r ≤ R₀ := by
    have : 0 < min ρ (min ε R₀) := lt_min hρ (lt_min hε hR₀)
    refine ⟨min ρ (min ε R₀) / 8, by linarith, ?_, ?_, ?_⟩
    · linarith [min_le_left ρ (min ε R₀)]
    · linarith [min_le_right ρ (min ε R₀), min_le_left ε R₀]
    · linarith [min_le_right ρ (min ε R₀), min_le_right ε R₀]
  have hK : IsCompact (closedBall (e x) (4 * r)) :=
    hK₀.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall h3)
  have hBρ : closedBall (e x) (4 * r) ⊆ ball (e x) ρ := closedBall_subset_ball h1
  have hBt := hBρ.trans hρt
  have hcB : ∀ {p : ℝ × X} {R : ℝ}, p ∈ closedBall (e x) R ↔ |p.1 - (e x).1| ≤ R ∧ dist p.2 a ≤ R := by
    intro p R
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq]
  have hKa : IsCompact (closedBall a (4 * r)) := by
    refine (hK.image continuous_snd).of_isClosed_subset isClosed_closedBall fun y hy =>
      ⟨((e x).1, y), hcB.2 ⟨by simp only [sub_self, abs_zero]; linarith, hy⟩, rfl⟩
  obtain ⟨η, hη, hηr, hroom⟩ := exists_room hstr h1 hKa hr
  have hflip : ∀ y ∈ ball a ρ, |f y - (e x).1| ≤ dist y a := fun y hy => by
    rw [hfa]
    by_cases h : y = a
    · rw [h]; simp
    · exact (hstr y hy a (mem_ball_self hρ) h).le
  -- the obstacle
  set Q₀ : Set (ℝ × X) := closedBall (e x) (4 * r) ∩ {p | f p.2 + η ≤ p.1} with hQ₀
  have hQc : IsCompact Q₀ := by
    refine hK.of_isClosed_subset ?_ inter_subset_left
    have h4 : ContinuousOn (fun p : ℝ × X => (f p.2 + η, p.1)) (closedBall (e x) (4 * r)) :=
      ((hstr.continuousOn.comp continuousOn_snd fun p hp => (mem_ball_prod.1 (hBρ hp)).2).add
        continuousOn_const).prodMk continuousOn_fst
    exact h4.preimage_isClosed_of_isClosed isClosed_closedBall OrderClosedTopology.isClosed_le'
  have hQt : Q₀ ⊆ e.target := inter_subset_left.trans hBt
  refine ⟨e.source ∩ e ⁻¹' ball (e x) r, e.symm '' Q₀, e.isOpen_inter_preimage isOpen_ball,
    ⟨hx, mem_ball_self hr⟩, fun z hz => ?_, (hQc.image_of_continuousOn
      (e.continuousOn_symm.mono hQt)).isClosed, ?_, ?_, ?_⟩
  · have := hεU (ball_subset_ball (by linarith) hz.2 : e z ∈ ball (e x) ε)
    rwa [mem_preimage, e.left_inv hz.1] at this
  · rintro _ ⟨p, hp, rfl⟩
    exact hεU (closedBall_subset_ball h2 hp.1)
  · rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hpS
    have h4 := (hgr p (hBρ hp.1)).1 hpS
    have h5 : f p.2 + η ≤ p.1 := hp.2
    linarith
  intro I c hc s₁ hs₁ hV hstay
  -- what a point of the curve in the chart ball satisfies
  have hbet : ∀ s ∈ I, s₁ ≤ s → c s ∈ e.source → e (c s) ∈ ball (e x) (4 * r) →
      f (e (c s)).2 ≤ (e (c s)).1 ∧ (e (c s)).1 < f (e (c s)).2 + η := by
    intro s hs' hss hsrc hb
    obtain ⟨h4, h5⟩ := hstay s hs' hss
    have hbρ := hBρ (ball_subset_closedBall hb)
    have hy := (mem_ball_prod.1 hbρ).2
    constructor
    · by_contra hlt
      rw [not_le] at hlt
      have hgb : (f (e (c s)).2, (e (c s)).2) ∈ ball (e x) ρ := mem_ball_prod.2
        ⟨(hflip _ hy).trans_lt hy, hy⟩
      have := lt_vertical he (e (c s)).2 hlt fun τ hτ => hρt (mem_ball_of_between hbρ hgb hτ)
      rw [show ((e (c s)).1, (e (c s)).2) = e (c s) from rfl, e.left_inv hsrc] at this
      exact disjoint_left.1 hs.disjoint_future ((hgr _ hgb).2 rfl) (hs.mem_future_of_lt this h4)
    · by_contra hle
      exact h5 ⟨e (c s), ⟨ball_subset_closedBall hb, not_lt.1 hle⟩, e.left_inv hsrc⟩
  -- the chart ball as an open set, the smaller ball as a compact set
  set W : Opens M := ⟨e.source ∩ e ⁻¹' ball (e x) (4 * r), e.isOpen_inter_preimage isOpen_ball⟩ with hW
  have hstep : ∀ s ∈ I, s₁ ≤ s → (∀ u ∈ Icc s₁ s, c u ∈ W) → e (c s) ∈ closedBall (e x) (3 * r) := by
    intro s hs' hss hu
    have h4 : C.CausalCurveOn W c s₁ s := (hc.curve s₁ hs₁ s hs').restrict le_rfl le_rfl le_top hu
    have h5 := h4.le_of_le le_rfl hss le_rfl
    have h6 := Causal.staticLe.dist_le ((he W (fun z hz => hz.1) _ (C.le_mem_left h5) _
      (C.le_mem_right h5)).1.1 h5)
    have b1 := hu s₁ ⟨le_rfl, hss⟩
    have b2 := hu s ⟨hss, le_rfl⟩
    have k1 := hbet s₁ hs₁ le_rfl b1.1 b1.2
    have k2 := hbet s hs' hss b2.1 b2.2
    have m1 := (mem_ball_prod.1 b1.2).2
    have m2 := (mem_ball_prod.1 b2.2).2
    have m3 := (mem_ball_prod.1 (show e (c s₁) ∈ ball (e x) r from hV.2)).2
    have hd : dist (e (c s₁)).2 (e (c s)).2 < r := by
      by_contra hd
      have := hroom _ (mem_closedBall.2 m1.le) _ (mem_closedBall.2 m2.le) (not_lt.1 hd)
      linarith [k1.1, k2.2]
    have hda : dist (e (c s)).2 a < 2 * r := by
      have := dist_triangle (e (c s)).2 (e (c s₁)).2 a
      rw [dist_comm (e (c s)).2 (e (c s₁)).2] at this
      linarith
    have h7 := abs_le.1 (hflip _ (mem_ball.2 (by linarith : dist (e (c s)).2 a < ρ)))
    exact hcB.2 ⟨abs_le.2 ⟨by linarith [k2.1], by linarith [k2.2]⟩, by linarith⟩
  -- the curve never leaves the chart ball
  have hin : ∀ s ∈ I, s₁ ≤ s → c s ∈ W := by
    intro s hs' hss
    by_contra hno
    have hcc : ContinuousOn c (Icc s₁ s) :=
      Causal.CurveOn.continuousOn C.isRelFamily_le (hc.curve s₁ hs₁ s hs')
    have hBc : IsCompact (Icc s₁ s ∩ c ⁻¹' (W : Set M)ᶜ) :=
      isCompact_Icc.of_isClosed_subset (hcc.preimage_isClosed_of_isClosed isClosed_Icc
        W.isOpen.isClosed_compl) inter_subset_left
    obtain ⟨σ, hσ, hσmin⟩ := hBc.exists_isLeast ⟨s, ⟨hss, le_rfl⟩, hno⟩
    have hσI : ∀ u ∈ Icc s₁ σ, u ∈ I := fun u hu =>
      hc.ordConnected.out hs₁ hs' ⟨hu.1, hu.2.trans hσ.1.2⟩
    have hσ1 : s₁ < σ := hσ.1.1.lt_of_ne fun h => hσ.2 (by
      rw [← h]; exact ⟨hV.1, ball_subset_ball (by linarith) hV.2⟩)
    have hbefore : ∀ u ∈ Ico s₁ σ, c u ∈ e.symm '' closedBall (e x) (3 * r) := by
      intro u hu
      have h4 : ∀ v ∈ Icc s₁ u, c v ∈ W := fun v hv => by
        by_contra hv'
        have := hσmin ⟨⟨hv.1, (hv.2.trans hu.2.le).trans hσ.1.2⟩, hv'⟩
        linarith [hv.2, hu.2]
      exact ⟨_, hstep u (hσI u ⟨hu.1, hu.2.le⟩) hu.1 h4, e.left_inv (h4 u ⟨hu.1, le_rfl⟩).1⟩
    have hsub3 : closedBall (e x) (3 * r) ⊆ closedBall (e x) (4 * r) :=
      closedBall_subset_closedBall (by linarith)
    have hcl : IsClosed (e.symm '' closedBall (e x) (3 * r)) :=
      ((hK.of_isClosed_subset isClosed_closedBall hsub3).image_of_continuousOn
        (e.continuousOn_symm.mono (hsub3.trans hBt))).isClosed
    have hlim : c σ ∈ e.symm '' closedBall (e x) (3 * r) := by
      have h4 : Tendsto c (𝓝[Ico s₁ σ] σ) (𝓝 (c σ)) :=
        ((hcc σ hσ.1).mono fun u hu => ⟨hu.1, hu.2.le.trans hσ.1.2⟩).tendsto
      haveI : (𝓝[Ico s₁ σ] σ).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hσ1.ne]
        exact ⟨hσ1.le, le_rfl⟩
      exact hcl.mem_of_tendsto h4 (eventually_mem_nhdsWithin.mono hbefore)
    obtain ⟨p, hp, hpσ⟩ := hlim
    have hpt := hBt (hsub3 hp)
    refine hσ.2 ?_
    rw [← hpσ]
    exact ⟨e.map_target hpt, by
      rw [mem_preimage, e.right_inv hpt]; exact closedBall_subset_ball (by linarith) hp⟩
  exact extensible_of_mem_closedBall hC hcaus he (R := 3 * r) (R' := 4 * r) (by linarith)
    (hK.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall (by linarith)))
    (ball_subset_closedBall.trans hBt) hc hs₁ fun s hs' hss => ⟨(hin s hs' hss).1,
      hstep s hs' hss fun u hu => hin u (hc.ordConnected.out hs₁ hs' hu) hu.1⟩

end Trap

/-! ## 5. The trap along the whole surface -/

section Global

variable {M : Type*} [TopologicalSpace M] {C : Causal.Causality M} {S P F : Set M}

theorem IsLocStatic.locallyCompactSpace (hl : IsLocStatic C) : LocallyCompactSpace M :=
  locallyCompactSpace_of_forall_openPartialHomeomorph fun x => by
    obtain ⟨X, _, _, _, e, hx, -⟩ := hl x
    exact ⟨ℝ × X, inferInstance, inferInstance, e, hx⟩

/-- **The trap above a sided surface**, compact or not: `S` closed, with sides `P`, `F`, has an open
neighbourhood `O₀` such that a causal curve that is in `(S ∪ F) ∩ O₀` from a time on is extensible. -/
theorem exists_trap_nhds [T2Space M] [SecondCountableTopology M] (hC : C.CausallyArcConnected)
    (hcaus : C.IsCausal) (hl : IsLocStatic C) (hs : IsSided C S P F) (hSc : IsClosed S) :
    ∃ O₀, IsOpen O₀ ∧ S ⊆ O₀ ∧ ∀ (I : Set ℝ) (c : ℝ → M), C.CausalCurveIn ⊤ I c → ∀ s₁ ∈ I,
      (∀ s ∈ I, s₁ ≤ s → c s ∈ (S ∪ F) ∩ O₀) → C.Extensible ⊤ I c := by
  haveI := hl.locallyCompactSpace
  -- a locally finite cover `v` by relatively compact open sets, and a closed one `w` inside it
  choose K hK hKx using fun x : M => exists_compact_mem_nhds x
  obtain ⟨v, hvo, hvu, hvf, hvK⟩ := precise_refinement (fun x => interior (K x))
    (fun _ => isOpen_interior) (eq_univ_of_forall fun x =>
      mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hKx x)⟩)
  obtain ⟨w, hwu, hwc, hwv⟩ := exists_iUnion_eq_closed_subset hvo (fun x => hvf.point_finite x) hvu
  have hwK : ∀ i, IsCompact (w i ∩ S) := fun i => (hK i).of_isClosed_subset ((hwc i).inter hSc)
    (inter_subset_left.trans ((hwv i).trans ((hvK i).trans interior_subset)))
  -- the traps
  have htrap : ∀ i, ∀ x ∈ w i ∩ S, ∃ V Q, IsOpen V ∧ x ∈ V ∧ V ⊆ v i ∧ IsClosed Q ∧ Q ⊆ v i ∧
      Disjoint Q S ∧ IsTrap C S F V Q := by
    intro i x hx
    obtain ⟨X, _, _, _, e, hxe, he⟩ := hl x
    obtain ⟨f, ρ, hg⟩ := exists_isGraphAt_of_isSided hs he hxe hx.2
    exact exists_isTrap hC hcaus he hxe hx.2 hg hs ((hvo i).mem_nhds (hwv i hx.1))
  choose! V Q hVo hxV hVv hQc hQv hQS hVQ using htrap
  have hfin : ∀ i, ∃ t : Finset M, (∀ x ∈ t, x ∈ w i ∩ S) ∧ w i ∩ S ⊆ ⋃ x ∈ t, V i x := fun i => by
    obtain ⟨t, ht, hcov⟩ := (hwK i).elim_nhds_subcover (V i) fun x hx =>
      (hVo i x hx).mem_nhds (hxV i x hx)
    exact ⟨t, ht, hcov⟩
  choose t ht hcov using hfin
  have hQ : IsClosed (⋃ i, ⋃ x ∈ t i, Q i x) :=
    (hvf.subset fun i => iUnion₂_subset fun x hx => hQv i x (ht i x hx)).isClosed_iUnion fun i =>
      (t i).finite_toSet.isClosed_biUnion fun x hx => hQc i x (ht i x hx)
  refine ⟨(⋃ i, ⋃ x ∈ t i, V i x) ∩ (⋃ i, ⋃ x ∈ t i, Q i x)ᶜ, ?_, fun z hz => ⟨?_, ?_⟩, ?_⟩
  · exact (isOpen_iUnion fun i => isOpen_biUnion fun x hx => hVo i x (ht i x hx)).inter
      hQ.isOpen_compl
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hwu ▸ mem_univ z : z ∈ ⋃ i, w i)
    exact mem_iUnion.2 ⟨i, hcov i ⟨hi, hz⟩⟩
  · simp only [mem_compl_iff, mem_iUnion, not_exists]
    exact fun i x hx hzQ => disjoint_left.1 (hQS i x (ht i x hx)) hzQ hz
  · intro I c hc s₁ hs₁ h
    obtain ⟨i, hi⟩ := mem_iUnion.1 (h s₁ hs₁ le_rfl).2.1
    obtain ⟨x, hx, hxs⟩ := mem_iUnion₂.1 hi
    exact hVQ i x (ht i x hx) I c hc s₁ hs₁ hxs fun s hs' hss => ⟨(h s hs' hss).1, fun hQs =>
      (h s hs' hss).2.2 (mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨x, hx, hQs⟩⟩)⟩

/-- A surface with sides that fill `M` is a Cauchy surface as soon as it meets every inextensible
causal curve. -/
theorem isCauchySurface_of_meets (hs : IsSided C S P F)
    (h : ∀ (I : Set ℝ) (c : ℝ → M), C.Inextensible ⊤ I c → ∃ s ∈ I, c s ∈ S) :
    C.IsCauchySurface S := by
  intro I c hc
  obtain ⟨s, hs', hsS⟩ := h I c hc
  refine ⟨c s, ⟨⟨s, hs', rfl⟩, hsS⟩, ?_⟩
  rintro _ ⟨⟨s', hs'', rfl⟩, hsS'⟩
  rcases le_total s s' with h | h
  · exact (hs.isAcausal _ hsS _ hsS' (hc.1.le_of_le hs' hs'' h)).symm
  · exact hs.isAcausal _ hsS' _ hsS (hc.1.le_of_le hs'' hs' h)

/-- One half of `exists_nhds_isCauchySurface`: the surfaces on or above `S`. -/
theorem exists_nhds_future [T2Space M] [SecondCountableTopology M] (hC : C.CausallyArcConnected)
    (hl : IsLocStatic C) (hs : IsSided C S P F) (hu : P ∪ S ∪ F = univ) (hS : C.IsCauchySurface S) :
    ∃ O₀, IsOpen O₀ ∧ S ⊆ O₀ ∧ ∀ S' P' F' : Set M, IsSided C S' P' F' → P' ∪ S' ∪ F' = univ →
      S ⊆ P' ∪ S' → (S ∪ F) ∩ (P' ∪ S') ⊆ O₀ → C.IsCauchySurface S' := by
  have hSc : IsClosed S := by
    have : S = Pᶜ ∩ Fᶜ := by
      rw [← GX.CylindricalRetract.compl_eq hs hu, ← GX.CylindricalRetract.compl_eq' hs hu]
      ext z
      exact ⟨fun h => ⟨Or.inl h, Or.inr h⟩, fun h => hs.mem_inter h.1 h.2.symm⟩
    rw [this]
    exact hs.isOpen_past.isClosed_compl.inter hs.isOpen_future.isClosed_compl
  obtain ⟨O₀, hO, hSO, htrap⟩ := exists_trap_nhds hC (isCausal_of_isSided hC hS hs) hl hs hSc
  refine ⟨O₀, hO, hSO, fun S' P' F' hs' hu' hSS' hreg => isCauchySurface_of_meets hs' fun I c hc => ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨_, ⟨⟨s₀, hs₀, rfl⟩, h0⟩, -⟩ := hS I c hc
  have hP0 : c s₀ ∈ P' := (hSS' h0).resolve_right (hno s₀ hs₀)
  refine hc.2 (htrap I c hc.1 s₀ hs₀ fun s hsI hss => ?_)
  have hSF : c s ∈ S ∪ F := hs.le_mem (hc.1.le_of_le hs₀ hsI hss) (Or.inl h0)
  -- the curve does not cross `S'`, so it stays below it
  have hP : c s ∈ P' := by
    by_contra hsP
    have hsF : c s ∈ F' := by
      rcases (hu' ▸ mem_univ (c s) : c s ∈ P' ∪ S' ∪ F') with (h | h) | h
      exacts [absurd h hsP, absurd h (hno s hsI), h]
    obtain ⟨_, ⟨u, -, rfl⟩, h1, h2⟩ := (isPreconnected_Icc.image c (Causal.CurveOn.continuousOn
      C.isRelFamily_le (hc.1.curve s₀ hs₀ s hsI))) P' F' hs'.isOpen_past hs'.isOpen_future (by
        rintro _ ⟨u, hu, rfl⟩
        rcases (hu' ▸ mem_univ (c u) : c u ∈ P' ∪ S' ∪ F') with (h | h) | h
        exacts [Or.inl h, absurd h (hno u (hc.1.ordConnected.out hs₀ hsI hu)), Or.inr h])
      ⟨_, ⟨s₀, ⟨le_rfl, hss⟩, rfl⟩, hP0⟩ ⟨_, ⟨s, ⟨hss, le_rfl⟩, rfl⟩, hsF⟩
    exact disjoint_left.1 hs'.disjoint h1 h2
  exact ⟨hSF, hreg ⟨hSF, Or.inl hP⟩⟩

/-- **Surfaces close to a Cauchy surface are Cauchy**, for a causally arc-connected, locally static
Causality on a Hausdorff, second countable `M`. `S` is a Cauchy surface with sides `P`, `F` that fill `M`, rough or not, compact
or not. It has an open neighbourhood `O₀` such that a surface `S'` with sides `P'`, `F'` that fill `M` is
a Cauchy surface if it is on or above `S` and what is between them is in `O₀`, or the same below `S`. -/
theorem exists_nhds_isCauchySurface [T2Space M] [SecondCountableTopology M]
    (hC : C.CausallyArcConnected) (hl : IsLocStatic C) (hs : IsSided C S P F)
    (hu : P ∪ S ∪ F = univ) (hS : C.IsCauchySurface S) :
    ∃ O₀, IsOpen O₀ ∧ S ⊆ O₀ ∧ ∀ S' P' F' : Set M, IsSided C S' P' F' → P' ∪ S' ∪ F' = univ →
      (S ⊆ P' ∪ S' ∧ (S ∪ F) ∩ (P' ∪ S') ⊆ O₀) ∨ (S ⊆ S' ∪ F' ∧ (P ∪ S) ∩ (S' ∪ F') ⊆ O₀) →
      C.IsCauchySurface S' := by
  have hswap : ∀ {A B D : Set M}, A ∪ B ∪ D = univ → D ∪ B ∪ A = univ := fun h => by
    rw [← h]; ext; simp only [mem_union]; tauto
  obtain ⟨O₁, h1, h2, h3⟩ := exists_nhds_future hC hl hs hu hS
  obtain ⟨O₂, k1, k2, k3⟩ := exists_nhds_future (C := C.dual)
    (Causal.Causality.dual_causallyArcConnectedOn.2 hC) hl.dual hs.dual (hswap hu)
    (Causal.Causality.dual_isCauchySurfaceOn.2 hS)
  refine ⟨O₁ ∩ O₂, h1.inter k1, subset_inter h2 k2, fun S' P' F' hs' hu' h => ?_⟩
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact h3 S' P' F' hs' hu' h (h'.trans inter_subset_left)
  · refine Causal.Causality.dual_isCauchySurfaceOn.1 (k3 S' F' P' hs'.dual (hswap hu')
      (by rwa [union_comm]) ?_)
    rw [union_comm S P, union_comm F' S']
    exact h'.trans inter_subset_right

end Global

/-! ## 6. Particle structures at κ = −1 -/

section Particle

open SingularChartStructure GX.SlicePushOffSeq

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {S S₀ Sm Sp : Set M}

/-- The Causality of record of a particle structure at κ = −1 is locally static. -/
theorem isLocStatic_particle (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality) :
    IsLocStatic C := fun x => by
  obtain ⟨X, i1, i2, i3, e, hx, he⟩ := exists_staticChartIso hA x
  exact ⟨X, i1, i2, i3, e, hx, he C hC⟩

/-- **A Cauchy surface, rough or not, has two sides and is a strict graph** (part (1)). `M` Hausdorff,
second countable, `A` a particle structure at κ = −1, `C` its Causality of record, `S` achronal and met
exactly once by every inextensible causal curve. Then `S` is closed and acausal, `I⁻(S)`, `S`, `I⁺(S)` fill
`M`, `I^±(S)` are the sides of `S`, and in every static chart `S` is a strict graph at each of its points. -/
theorem sides_and_graph [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (hach : C.IsAchronal S) (hS : C.IsCauchySurface S) :
    C.Iminus ⊤ S ∪ S ∪ C.Iplus ⊤ S = univ ∧ IsSided C S (C.Iminus ⊤ S) (C.Iplus ⊤ S) ∧
      (∀ (X : Type) [MetricSpace X] [Causal.GeodesicSpace X] (e : OpenPartialHomeomorph M (ℝ × X))
        (a : X) (ν : X → ℝ) (w₀ : EuclideanSpace ℝ (Fin 2)), IsStaticChart A e a ν w₀ →
          ∀ x ∈ e.source, x ∈ S → ∃ f ρ, IsGraphAt e S x f ρ) ∧
      IsClosed S ∧ C.IsAcausal S := by
  have harc := causallyArcConnected hC
  have hl := isLocStatic_particle hA hC
  have hu := union_eq_univ harc (pushUp_particle hA hC) hl hS
  have hs := isSided harc (pushUp_particle hA hC) hl hS hach
  refine ⟨hu, hs, fun X _ _ e a ν w₀ hchart x hx hxS =>
    exists_isGraphAt_of_isSided hs (hchart.iso C hC) hx hxS, ?_, hs.isAcausal⟩
  have : S = (C.Iminus ⊤ S)ᶜ ∩ (C.Iplus ⊤ S)ᶜ := by
    rw [← GX.CylindricalRetract.compl_eq hs hu, ← GX.CylindricalRetract.compl_eq' hs hu]
    ext z
    exact ⟨fun h => ⟨Or.inl h, Or.inr h⟩, fun h => hs.mem_inter h.1 h.2.symm⟩
  rw [this]
  exact hs.isOpen_past.isClosed_compl.inter hs.isOpen_future.isClosed_compl

/-- **Surfaces close to a Cauchy surface are Cauchy** (part (2)). The hypotheses are those of
`sides_and_graph`: `S` may be rough, and need not be compact. -/
theorem exists_nhds_isCauchySurface_particle [T2Space M] [SecondCountableTopology M]
    (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality) (hach : C.IsAchronal S)
    (hS : C.IsCauchySurface S) :
    ∃ O₀, IsOpen O₀ ∧ S ⊆ O₀ ∧ ∀ S' P' F' : Set M, IsSided C S' P' F' → P' ∪ S' ∪ F' = univ →
      (S ⊆ P' ∪ S' ∧ (S ∪ C.Iplus ⊤ S) ∩ (P' ∪ S') ⊆ O₀) ∨
        (S ⊆ S' ∪ F' ∧ (C.Iminus ⊤ S ∪ S) ∩ (S' ∪ F') ⊆ O₀) →
      C.IsCauchySurface S' := by
  obtain ⟨hu, hs, -⟩ := sides_and_graph hA hC hach hS
  exact exists_nhds_isCauchySurface (causallyArcConnected hC) (isLocStatic_particle hA hC) hs hu hS

/-- A space-like surface of record with sides, met by every inextensible causal curve, is a Cauchy surface
of record. -/
theorem isCauchySurfaceFor_of_isSided {P F : Set M} (hC : C.toPrecausality = A.precausality)
    (hSs : A.IsSpacelikeSurface S) (hs : IsSided C S P F) (hS : C.IsCauchySurface S) :
    A.IsCauchySurfaceFor C S :=
  ⟨hC, hSs, hs.isAcausal_record hC, hs.isAcausal, hs.isAchronal, hS⟩

/-- The sides of the upper surface of a slab about a sided surface that fills `M` fill `M`. -/
theorem union_eq_univ_of_slab (hC : C.CausallyArcConnected)
    (hu : C.Iminus ⊤ S₀ ∪ S₀ ∪ C.Iplus ⊤ S₀ = univ) (hsm : IsSided C Sm (C.Iminus ⊤ Sm) (C.Iplus ⊤ Sm))
    (hsp : IsSided C Sp (C.Iminus ⊤ Sp) (C.Iplus ⊤ Sp))
    (hsub : S₀ ⊆ C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp)
    (hfr : frontier (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) ⊆ Sm ∪ Sp) :
    C.Iminus ⊤ Sp ∪ Sp ∪ C.Iplus ⊤ Sp = univ := by
  refine eq_univ_of_forall fun z => ?_
  rcases (hu ▸ mem_univ z : z ∈ C.Iminus ⊤ S₀ ∪ S₀ ∪ C.Iplus ⊤ S₀) with (⟨s, hs, hzs⟩ | hz) | ⟨s, hs, hsz⟩
  · obtain ⟨s', hs', h⟩ := (hsub hs).2
    exact Or.inl (Or.inl ⟨s', hs', C.lt_trans hzs h⟩)
  · exact Or.inl (Or.inl (hsub hz).2)
  by_cases hzN : z ∈ C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp
  · exact Or.inl (Or.inl hzN.2)
  -- the curve from `s` to `z` leaves the slab, through `Sp`
  obtain ⟨c, hc, h0, h1⟩ := (hC ⊤ le_rfl s z).2.1 hsz
  have hcc : ContinuousOn c (Icc 0 1) := Causal.CurveOn.continuousOn C.isRelFamily_lt hc
  obtain ⟨t, ht, htf⟩ : ∃ t ∈ Icc (0 : ℝ) 1, c t ∈ frontier (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) := by
    by_contra hno
    push Not at hno
    have hNo : IsOpen (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) := C.isOpen_Iplus.inter C.isOpen_Iminus
    have hcl : ∀ t ∈ Icc (0 : ℝ) 1, c t ∉ C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp →
        c t ∈ (closure (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp))ᶜ := fun t ht h h' =>
      hno t ht (by rw [hNo.frontier_eq]; exact ⟨h', h⟩)
    obtain ⟨w, -, hw1, hw2⟩ := (isPreconnected_Icc.image c hcc) _ _ hNo isClosed_closure.isOpen_compl
      (by
        rintro _ ⟨t, ht, rfl⟩
        exact (em _).imp id (hcl t ht))
      ⟨c 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, h0 ▸ hsub hs⟩
      ⟨c 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, hcl 1 ⟨zero_le_one, le_rfl⟩ (h1 ▸ hzN)⟩
    exact hw2 (subset_closure hw1)
  have hst : C.le ⊤ s (c t) := h0 ▸ hc.causalCurveOn.le_of_le le_rfl ht.1 ht.2
  have htz : C.le ⊤ (c t) z := h1 ▸ hc.causalCurveOn.le_of_le ht.1 ht.2 le_rfl
  rcases hfr htf with h | h
  · rcases hsm.future _ _ hst (Or.inr (hsub hs).1) with e | h'
    · exact absurd (hsub hs).1 (disjoint_left.1 hsm.disjoint_future (e ▸ h))
    · exact absurd h' (disjoint_left.1 hsm.disjoint_future h)
  · rcases hsp.le_mem htz (Or.inl h) with h' | h'
    · exact Or.inl (Or.inr h')
    · exact Or.inr h'

/-- **The two faces of a thin slab about a Cauchy surface of record are Cauchy surfaces of record**
(part (3), for the clauses that the push-offs satisfy). `S₀` has an open neighbourhood `O₀` such that, if
`S₋`, `S₊` are space-like surfaces of record sided by their chronological past and future, with `S₀` in
the slab `I⁺(S₋) ∩ I⁻(S₊)`, the frontier of the slab `S₋ ∪ S₊` and its closure in `O₀`, then `S₋` and `S₊`
are Cauchy surfaces of record. -/
theorem exists_nhds_slab [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hS : A.IsCauchySurfaceFor C S₀) :
    ∃ O₀, IsOpen O₀ ∧ S₀ ⊆ O₀ ∧ ∀ Sm Sp : Set M, A.IsSpacelikeSurface Sm → A.IsSpacelikeSurface Sp →
      IsSided C Sm (C.Iminus ⊤ Sm) (C.Iplus ⊤ Sm) → IsSided C Sp (C.Iminus ⊤ Sp) (C.Iplus ⊤ Sp) →
      S₀ ⊆ C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp → closure (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) ⊆ O₀ →
      frontier (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) = Sm ∪ Sp →
      A.IsCauchySurfaceFor C Sm ∧ A.IsCauchySurfaceFor C Sp := by
  obtain ⟨hC, -, -, -, hach, hS⟩ := hS
  have harc := causallyArcConnected hC
  obtain ⟨hu, hs, -⟩ := sides_and_graph hA hC hach hS
  obtain ⟨O₀, hO, hSO, h⟩ := exists_nhds_isCauchySurface_particle hA hC hach hS
  refine ⟨O₀, hO, hSO, fun Sm Sp hm hp hsm hsp hsub hcl hfr => ?_⟩
  have hfS : Sm ∪ Sp ⊆ O₀ := hfr ▸ frontier_subset_closure.trans hcl
  have hswap : ∀ {A B D : Set M}, A ∪ B ∪ D = univ → D ∪ B ∪ A = univ := fun h => by
    rw [← h]; ext; simp only [mem_union]; tauto
  have hup := union_eq_univ_of_slab harc hu hsm hsp hsub hfr.subset
  have hum : C.Iminus ⊤ Sm ∪ Sm ∪ C.Iplus ⊤ Sm = univ := by
    refine hswap (union_eq_univ_of_slab (C := C.dual) (S₀ := S₀) (Sm := Sp) (Sp := Sm)
      (Causal.Causality.dual_causallyArcConnectedOn.2 harc) (hswap hu) hsp.dual hsm.dual
      (fun z hz => (hsub hz).symm) ?_)
    rw [inter_comm, union_comm]
    exact hfr.subset
  constructor
  · refine isCauchySurfaceFor_of_isSided hC hm hsm (h Sm _ _ hsm hum
      (Or.inr ⟨fun z hz => Or.inr (hsub hz).1, ?_⟩))
    rintro z ⟨hz | hz, hz' | hz'⟩
    · exact hfS (Or.inl hz')
    · obtain ⟨s, hs', hzs⟩ := hz
      obtain ⟨s', hs'', hss⟩ := (hsub hs').2
      exact hcl (subset_closure ⟨hz', s', hs'', C.lt_trans hzs hss⟩)
    all_goals exact hSO hz
  · refine isCauchySurfaceFor_of_isSided hC hp hsp (h Sp _ _ hsp hup
      (Or.inl ⟨fun z hz => Or.inl (hsub hz).2, ?_⟩))
    rintro z ⟨hz | hz, hz' | hz'⟩
    · exact hSO hz
    · exact hSO hz
    · obtain ⟨s, hs', hsz⟩ := hz
      obtain ⟨s', hs'', hss⟩ := (hsub hs').1
      exact hcl (subset_closure ⟨⟨s', hs'', C.lt_trans hss hsz⟩, hz'⟩)
    · exact hfS (Or.inr hz')

/-- **The push-offs of a Cauchy surface of record can be taken Cauchy** (part (3)):
`GX.SlicePushOffSeq.exists_slicePushOff_of_countable_components` with one clause more, the first one:
`S₋` and `S₊` are Cauchy surfaces of record, for every `ε ≤ ε₀`. The other clauses are those of that
theorem, unchanged. -/
theorem exists_slicePushOff_isCauchySurfaceFor [T2Space M] (hA : A.IsParticleStructure)
    (hS : A.IsCauchySurfaceFor C S₀) [Countable (ConnectedComponents S₀)] {O : Set M}
    (hO : IsOpen O) (hSO : S₀ ⊆ O) {p : M} (hp : p ∈ S₀) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Causal.GeodesicSpace X) (_ : LocallyCompactSpace X)
      (e : OpenPartialHomeomorph M (ℝ × X)) (ν : X → ℝ) (w₀ : EuclideanSpace ℝ (Fin 2))
      (f : X → ℝ) (ρ ε₀ : ℝ), p ∈ e.source ∧ IsStaticChart A e (e p).2 ν w₀ ∧
      (p ∈ A.sing → ∀ y ∈ e.source, (e y).2 = (e p).2 ↔ y ∈ A.sing) ∧
      (∃ R₀ > 0, ∀ R, 0 < R → R ≤ R₀ → Nonempty (ball (e p).2 R ≃ₜ ℂ)) ∧
      IsGraphAt e S₀ p f ρ ∧ 0 < ε₀ ∧ ε₀ < ρ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ Sm Sp : Set M,
        (A.IsCauchySurfaceFor C Sm ∧ A.IsCauchySurfaceFor C Sp) ∧
        (A.IsSpacelikeSurface Sm ∧ A.IsSpacelikeSurface Sp ∧ Sm ⊆ O ∧ Sp ⊆ O ∧
          Nonempty (S₀ ≃ₜ Sm) ∧ Nonempty (S₀ ≃ₜ Sp) ∧
          Disjoint S₀ Sp ∧ Disjoint Sm S₀ ∧ Disjoint Sm Sp ∧
          Sm ⊆ C.Iminus ⊤ S₀ ∧ S₀ ⊆ C.Iminus ⊤ Sp) ∧
        (∀ q ∈ ball (e p) ρ, (e.symm q ∈ Sp ↔ q.1 = f q.2 + ε) ∧
          (e.symm q ∈ Sm ↔ q.1 = f q.2 - ε)) ∧
        (IsSided C S₀ (C.Iminus ⊤ S₀) (C.Iplus ⊤ S₀) ∧ IsSided C Sm (C.Iminus ⊤ Sm) (C.Iplus ⊤ Sm) ∧
          IsSided C Sp (C.Iminus ⊤ Sp) (C.Iplus ⊤ Sp)) ∧
        (IsOpen (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) ∧ S₀ ⊆ C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp ∧
          closure (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) ⊆ O ∧
          frontier (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) = Sm ∪ Sp ∧
          ∃ Ψ : S₀ × ℝ ≃ₜ (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp : Set M), ∀ z : S₀, (Ψ (z, 0) : M) = z ∧
            ∀ s s', s < s' → C.lt ⊤ (Ψ (z, s) : M) (Ψ (z, s'))) ∧
        ∀ γ, A.IsCurve (KLe (-1)) γ → γ 0 ∈ S₀ → γ 1 ∈ Sp → ∀ s ∈ Icc (0 : ℝ) 1,
          γ s ∈ (S₀ ∪ C.Iplus ⊤ S₀) ∩ (Sp ∪ C.Iminus ⊤ Sp) ∧
            γ s ∈ closure (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) := by
  haveI := secondCountableTopology_of_isCauchySurfaceFor hA hS
  obtain ⟨O₀, hO₀, hSO₀, hslab⟩ := exists_nhds_slab hA hS
  obtain ⟨X, i1, i2, i3, e, ν, w₀, f, ρ, ε₀, k1, k2, k3, k4, k5, k6, k7, hall⟩ :=
    exists_slicePushOff_of_countable_components hA hS (hO.inter hO₀) (subset_inter hSO hSO₀) hp
  refine ⟨X, i1, i2, i3, e, ν, w₀, f, ρ, ε₀, k1, k2, k3, k4, k5, k6, k7, fun ε h h' => ?_⟩
  obtain ⟨Sm, Sp, ⟨a1, a2, a3, a4, a5⟩, b, ⟨c1, c2, c3⟩, ⟨d1, d2, d3, d4, d5⟩, g⟩ := hall ε h h'
  exact ⟨Sm, Sp, hslab Sm Sp a1 a2 c2 c3 d2 (d3.trans inter_subset_right) d4,
    ⟨a1, a2, a3.trans inter_subset_left, a4.trans inter_subset_left, a5⟩, b, ⟨c1, c2, c3⟩,
    ⟨d1, d2, d3.trans inter_subset_left, d4, d5⟩, g⟩

end Particle

/-! ## 7. An instance with a rough surface -/

section Graphs

variable {X : Type} [MetricSpace X] [Causal.GeodesicSpace X] {g : X → ℝ} {k : ℝ}

/-- **A graph of slope `≤ k < 1` in a static spacetime has sides**: what is below it and above it. -/
theorem isSided_graph (hk : k < 1) (hg : ∀ x y, |g x - g y| ≤ k * dist x y) :
    IsSided (Causal.staticCausality X) {p : ℝ × X | p.1 = g p.2} {p | p.1 < g p.2}
      {p | g p.2 < p.1} := by
  have hgc : Continuous g := (LipschitzWith.of_dist_le_mul (K := (max k 0).toNNReal) fun x y => by
    rw [Real.dist_eq, Real.coe_toNNReal _ (le_max_right _ _)]
    exact (hg x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)).continuous
  have hgs : Continuous fun p : ℝ × X => g p.2 := hgc.comp continuous_snd
  have hcl : ∀ σ : ℝ, ∀ p : ℝ × X, Tendsto (fun s : ℝ => ((p.1 + σ * s, p.2) : ℝ × X)) (𝓝[>] 0) (𝓝 p) := by
    intro σ p
    have h : Continuous fun s : ℝ => ((p.1 + σ * s, p.2) : ℝ × X) := by fun_prop
    have := h.tendsto 0
    simp only [mul_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  -- `t − g` increases strictly along the causal relation
  have hinc : ∀ p q, (Causal.staticCausality X).le ⊤ p q → p = q ∨ p.1 - g p.2 < q.1 - g q.2 := by
    intro p q h
    have h1 := Causal.staticCausality.le_top_iff.1 h
    have h2 := (abs_le.1 (hg p.2 q.2)).1
    rcases (dist_nonneg (x := p.2) (y := q.2)).eq_or_lt with h0 | h0
    · have h3 := dist_eq_zero.1 h0.symm
      rcases (dist_nonneg.trans h1).eq_or_lt with h4 | h4
      · exact Or.inl (Prod.ext (by linarith) h3)
      · right; rw [h3]; linarith
    · right; nlinarith
  refine ⟨isOpen_lt continuous_fst hgs, isOpen_lt hgs continuous_fst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert isOpen_univ using 1
    refine eq_univ_of_forall fun p => ?_
    rcases lt_trichotomy p.1 (g p.2) with h | h | h
    exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h]
  · exact disjoint_left.2 fun p (h : p.1 < g p.2) (h' : p.1 = g p.2) => h.ne h'
  · exact disjoint_left.2 fun p (h : p.1 = g p.2) (h' : g p.2 < p.1) => h'.ne h.symm
  · exact disjoint_left.2 fun p (h : p.1 < g p.2) (h' : g p.2 < p.1) => lt_asymm h h'
  · intro p (hp : p.1 = g p.2)
    refine mem_closure_of_tendsto (hcl (-1) p) (eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) => ?_)
    show p.1 + -1 * s < g p.2
    linarith
  · intro p (hp : p.1 = g p.2)
    refine mem_closure_of_tendsto (hcl 1 p) (eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) => ?_)
    show g p.2 < p.1 + 1 * s
    linarith
  · intro p q h hp
    rcases hinc p q h with h' | h'
    · exact Or.inl h'.symm
    · refine Or.inr (show g q.2 < q.1 from ?_)
      rcases hp with (hp : p.1 = g p.2) | (hp : g p.2 < p.1) <;> linarith
  · intro p q h hq
    rcases hinc p q h with h' | h'
    · exact Or.inl h'
    · refine Or.inr (show p.1 < g p.2 from ?_)
      rcases hq with (hq : q.1 = g q.2) | (hq : q.1 < g q.2) <;> linarith

/-- **A bounded graph of slope `≤ k < 1` over a complete base is a Cauchy surface.** -/
theorem isCauchySurface_graph [CompleteSpace X] (hk : k < 1) (hg : ∀ x y, |g x - g y| ≤ k * dist x y)
    {B : ℝ} (hB : ∀ x, |g x| ≤ B) :
    (Causal.staticCausality X).IsCauchySurface {p : ℝ × X | p.1 = g p.2} := by
  have hs := isSided_graph hk hg
  have h := (Causal.staticCausality.isCauchyTimeFunction_sub g (fun x y => (hg x y).trans
      (mul_le_of_le_one_left dist_nonneg hk.le)) hB).isCauchySurface
    Causal.staticCausality.causallyArcConnected Causal.staticCausality.stronglyCausal
    Causal.staticCausality.Jminus_ne_singleton Causal.staticCausality.Jplus_ne_singleton
    fun x y hxy hne => by
      have h1 := Causal.staticCausality.le_top_iff.1 hxy
      have h2 := (abs_le.1 (hg x.2 y.2)).1
      have h3 := Causal.staticCausality.fst_lt_of_le hxy hne
      show x.1 - g x.2 < y.1 - g y.2
      have := dist_nonneg (x := x.2) (y := y.2)
      rcases this.eq_or_lt with h0 | h0
      · rw [← h0, mul_zero] at h2; linarith
      · nlinarith
  have hset : ((fun p : ℝ × X => p.1 - g p.2) ⁻¹' {0}) = {p | p.1 = g p.2} := by
    ext p; simp [sub_eq_zero]
  rwa [hset] at h

omit [Causal.GeodesicSpace X] in
/-- **Small pushes of a graph over a compact ball stay in a given neighbourhood**: `S` the graph of `g`,
`O ⊇ S` open, `b` a point of the base. For small `ε > 0` the graph `S'` of
`g + ε max(0, 1 − d(·, b))` is above `S`, not equal to it, and what is between them is in `O`. -/
theorem exists_graph_push [ProperSpace X] (hk : k < 1) (hg : ∀ x y, |g x - g y| ≤ k * dist x y)
    {O : Set (ℝ × X)} (hO : IsOpen O) (hSO : {p : ℝ × X | p.1 = g p.2} ⊆ O) (b : X) :
    ∃ g' : X → ℝ, (∃ k' < 1, ∀ x y, |g' x - g' y| ≤ k' * dist x y) ∧ (∀ x, g x ≤ g' x ∧ g' x ≤ g x + 1) ∧
      g b < g' b ∧ ∀ p : ℝ × X, g p.2 ≤ p.1 → p.1 ≤ g' p.2 → p ∈ O := by
  have hgc : Continuous g := (LipschitzWith.of_dist_le_mul (K := (max k 0).toNNReal) fun x y => by
    rw [Real.dist_eq, Real.coe_toNNReal _ (le_max_right _ _)]
    exact (hg x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)).continuous
  have hK : IsCompact ((fun x => (g x, x)) '' closedBall b 1) :=
    (isCompact_closedBall b 1).image (hgc.prodMk continuous_id)
  obtain ⟨δ, hδ, hδO⟩ := hK.exists_thickening_subset_open hO (by
    rintro _ ⟨x, -, rfl⟩; exact hSO rfl)
  set ε := min (min (δ / 2) ((1 - k) / 2)) 1 with hε
  have hε0 : 0 < ε := lt_min (lt_min (by linarith) (by linarith)) one_pos
  have hε1 : ε ≤ (1 - k) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε2 : ε ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ 1 := min_le_right _ _
  set β : X → ℝ := fun x => max 0 (1 - dist x b) with hβ
  have hβ0 : ∀ x, 0 ≤ β x := fun x => le_max_left _ _
  have hβ1 : ∀ x, β x ≤ 1 := fun x => max_le zero_le_one (by linarith [dist_nonneg (x := x) (y := b)])
  have hβL : ∀ x y, |β x - β y| ≤ dist x y := fun x y => by
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, show 1 - dist x b - (1 - dist y b) = -(dist x b - dist y b) by ring, abs_neg]
    exact max_le dist_nonneg (abs_dist_sub_le x y b)
  refine ⟨fun x => g x + ε * β x, ⟨k + ε, by linarith, fun x y => ?_⟩, fun x => ?_, ?_, ?_⟩
  · have h1 := hg x y
    have h2 := mul_le_mul_of_nonneg_left (hβL x y) hε0.le
    rw [show g x + ε * β x - (g y + ε * β y) = (g x - g y) + ε * (β x - β y) by ring, add_mul]
    refine (abs_add_le _ _).trans (add_le_add h1 ?_)
    rwa [abs_mul, abs_of_pos hε0]
  · have h1 := mul_nonneg hε0.le (hβ0 x)
    have h2 := mul_le_mul hε3 (hβ1 x) (hβ0 x) zero_le_one
    constructor <;> linarith
  · have : β b = 1 := by simp [hβ]
    simp only [this]; linarith
  · intro p h1 h2
    by_cases hp : dist p.2 b ≤ 1
    · refine hδO (mem_thickening_iff.2 ⟨_, ⟨p.2, hp, rfl⟩, ?_⟩)
      rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_nonneg (by linarith)]
      have := mul_le_mul_of_nonneg_left (hβ1 p.2) hε0.le
      exact max_lt (by linarith) hδ
    · have : β p.2 = 0 := max_eq_left (by linarith [not_le.1 hp])
      simp only [this, mul_zero, add_zero] at h2
      exact hSO (le_antisymm h2 h1)

end Graphs

section Instance

/-- The chord between a point of `F(s, ·)` and one of `F(0, ·)`: `kMetric` is `2⟨x, x₀⟩/cosh s − 2`. -/
theorem kMetric_normalEvol_sub (s : ℝ) (x x₀ : HypSn) :
    kMetric (-1) ((normalEvol (s, x) : KAmb 2) - (normalEvol (0, x₀) : KAmb 2)) =
      2 * (kPolar (-1) (x : KAmb 2) x₀ / Real.cosh s) - 2 := by
  have h1 := adsCoords_eq_one (normalEvol (s, x))
  have h2 := adsCoords_eq_one (normalEvol (0, x₀))
  have h3 : ((normalEvol (s, x) : KAmb 2)).1 = (Real.cosh s)⁻¹ * (x : KAmb 2).1 := normalEvolPt_fst _ _
  have h4 : ((normalEvol (s, x) : KAmb 2)).2.2 = (Real.cosh s)⁻¹ • (x : KAmb 2).2.2 :=
    normalEvolPt_snd_snd _ _
  have h5 : ((normalEvol (0, x₀) : KAmb 2)).1 = (x₀ : KAmb 2).1 :=
    (normalEvolPt_fst _ _).trans (by simp)
  have h6 : ((normalEvol (0, x₀) : KAmb 2)).2.2 = (x₀ : KAmb 2).2.2 :=
    (normalEvolPt_snd_snd _ _).trans (by simp)
  have h7 : ((normalEvol (0, x₀) : KAmb 2)).2.1 = 0 := (normalEvol_t _).trans (by simp)
  have h8 := (mem_hypSnSet_iff.1 x₀.2).1
  have h9 : kPolar (-1) (x : KAmb 2) x₀ / Real.cosh s = ((normalEvol (s, x) : KAmb 2)).1 *
      ((normalEvol (0, x₀) : KAmb 2)).1 - inner ℝ ((normalEvol (s, x) : KAmb 2)).2.2
        ((normalEvol (0, x₀) : KAmb 2)).2.2 := by
    rw [h3, h4, h5, h6, inner_smul_left]
    simp only [kPolar, Causal.Flat.minkB, h8, mul_zero, neg_zero, zero_add, conj_trivial]
    ring
  rw [h9]
  simp only [kMetric, Causal.Flat.minkQ, Prod.fst_sub, Prod.snd_sub, norm_sub_sq_real]
  rw [h7] at h2 ⊢
  nlinarith

/-- Two elementary bounds: with `s = min(d, 1)/2`, a small `tanh s` bounds `d`. -/
theorem cone_bound {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ Real.sinh (min d 1 / 2) / Real.cosh (min d 1 / 2) ∧
      (Real.sinh (min d 1 / 2) / Real.cosh (min d 1 / 2) < 1 / 4 →
        2 * (Real.cosh d / Real.cosh (min d 1 / 2)) - 2 ≤
          32 * (Real.sinh (min d 1 / 2) / Real.cosh (min d 1 / 2)) ^ 2) := by
  set s := min d 1 / 2 with hs
  have hs0 : 0 ≤ s := by have := le_min hd zero_le_one; linarith
  have hs1 : s ≤ 1 / 2 := by have := min_le_right d 1; linarith
  have hc := Real.cosh_pos s
  have hcosh : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 → Real.cosh x ≤ 1 + x ^ 2 := by
    intro x h0 h1
    have h3 : x ^ 2 / 2 ≤ 1 := by nlinarith
    have h4 := Real.abs_exp_sub_one_le (x := x ^ 2 / 2) (by rwa [abs_of_nonneg (by positivity)])
    rw [abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / 2)] at h4
    linarith [Real.cosh_le_exp_half_sq x, le_abs_self (Real.exp (x ^ 2 / 2) - 1)]
  have hc2 : Real.cosh s ≤ 2 := (hcosh hs0 (by linarith)).trans (by nlinarith)
  have hsh : s ≤ Real.sinh s := Real.self_le_sinh_iff.2 hs0
  have ht : s / 2 ≤ Real.sinh s / Real.cosh s := by
    rw [le_div_iff₀ hc]; nlinarith
  refine ⟨div_nonneg (hs0.trans hsh) hc.le, fun h => ?_⟩
  have hd1 : d < 1 := by
    by_contra hd1
    have : s = 1 / 2 := by rw [hs, min_eq_right (not_lt.1 hd1)]
    linarith
  have hsd : s = d / 2 := by rw [hs, min_eq_left hd1.le]
  have h1 : Real.cosh d / Real.cosh s ≤ Real.cosh d := div_le_self (Real.cosh_pos d).le (Real.one_le_cosh s)
  have h2 := hcosh hd hd1.le
  have h3 : d ≤ 4 * (Real.sinh s / Real.cosh s) := by linarith
  nlinarith

open HypPlaneCone in
/-- **The graph of `min(d(·, b), 1)/2` is not a space-like surface of record** in `ℝ × HypPlaneCone θ`,
`b` a point off the apex: it has a cone point at `(0, b)`. -/
theorem rough_graph (θ : ℝ) [Fact (0 < θ)] {b : HypPlaneCone θ} (hb : b ≠ apex) :
    ¬ (selfConeStructure θ).fuchsK.IsSpacelikeSurface
      {p : ℝ × HypPlaneCone θ | p.1 = min (dist p.2 b) 1 / 2} := by
  intro hS
  -- a chart of the atlas at `(0, b)`
  have hreg : ((0 : ℝ), b) ∈ (selfConeStructure θ).fuchsK.singᶜ := fun h => hb h.2
  obtain ⟨_, ⟨e, ⟨φ₀, δ, h1, h2, rfl⟩, rfl⟩, hbe⟩ := mem_support.1
    (by rw [(selfConeStructure θ).fuchsK.support_eq]; exact hreg)
  have hz : ((0 : ℝ), b) ∈ {p : ℝ × HypPlaneCone θ | p.1 = min (dist p.2 b) 1 / 2} ∩
      (selfConeStructure θ).fuchsK.singᶜ := ⟨by simp, hreg⟩
  obtain ⟨V, hV, hVe, D, hD, f, hf, -, hfD, hpos⟩ := hS.2.2.2 _ hz _ ⟨_, ⟨φ₀, δ, h1, h2, rfl⟩, rfl⟩ hbe
  set E := fuchsKChart (hypSectorChart θ φ₀ δ h1 h2) with hE
  have hbs : b ∈ sector θ φ₀ δ := by
    rw [fuchsKChart_source, hypSectorChart_source] at hbe; exact hbe.2
  obtain ⟨v₀, hv₀, hfv₀⟩ : ((E ((0 : ℝ), b) : kModel (-1) 2) : KAmb 2) ∈ f '' D :=
    hfD ▸ ⟨_, ⟨hz, mem_of_mem_nhds hV⟩, rfl⟩
  replace hfv₀ : f v₀ = ((E ((0 : ℝ), b) : kModel (-1) 2) : KAmb 2) := hfv₀
  have hzero : (f v₀).2.1 = 0 := by rw [hfv₀]; exact (normalEvol_t _).trans (by simp)
  -- on `D`, the time `tanh s` bounds the chord
  have hkey : ∀ v ∈ D, 0 ≤ (f v).2.1 ∧
      ((f v).2.1 < 1 / 4 → kMetric (-1) (f v - f v₀) ≤ 32 * (f v).2.1 ^ 2) := by
    intro v hv
    obtain ⟨⟨s, y⟩, ⟨⟨hsy, -⟩, hyV⟩, hyf⟩ : f v ∈ _ := hfD ▸ mem_image_of_mem f hv
    replace hyf : ((E (s, y) : kModel (-1) 2) : KAmb 2) = f v := hyf
    replace hsy : s = min (dist y b) 1 / 2 := hsy
    have hys : y ∈ sector θ φ₀ δ := by
      have := hVe hyV
      rw [fuchsKChart_source, hypSectorChart_source] at this; exact this.2
    have ht : (f v).2.1 = Real.sinh s / Real.cosh s := by rw [← hyf]; exact normalEvol_t _
    have hp : kPolar (-1) (hypSectorChart θ φ₀ δ h1 h2 y : KAmb 2) (hypSectorChart θ φ₀ δ h1 h2 b) =
        Real.cosh (dist y b) := by
      rw [hypSectorChart_apply, hypSectorChart_apply, kPolar_hypPlaneEmb]
      congr 1
      exact dist_sectorMap (β := 2 * Real.pi) h1 (by linarith) hys hbs
    have hm : kMetric (-1) (f v - f v₀) = 2 * (Real.cosh (dist y b) / Real.cosh s) - 2 := by
      rw [← hyf, hfv₀, ← hp]
      exact kMetric_normalEvol_sub _ _ _
    rw [ht, hm, hsy]
    exact cone_bound dist_nonneg
  -- the differential kills the time
  have hdf : HasFDerivAt f (fderiv ℝ f v₀) v₀ :=
    ((hf.contDiffAt (hD.mem_nhds hv₀)).differentiableAt one_ne_zero).hasFDerivAt
  set v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 with hv
  have hv0 : v ≠ 0 := fun h => by simpa [hv] using congrArg norm h
  have hline : HasDerivAt (fun h : ℝ => f (v₀ + h • v)) (fderiv ℝ f v₀ v) 0 := by
    have h1 : HasDerivAt (fun h : ℝ => v₀ + h • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add v₀
    have h2 : HasFDerivAt f (fderiv ℝ f v₀) (v₀ + (0 : ℝ) • v) := by simpa using hdf
    exact h2.comp_hasDerivAt 0 h1
  have hDev : ∀ᶠ h : ℝ in 𝓝 0, v₀ + h • v ∈ D := by
    have h1 : Continuous fun h : ℝ => v₀ + h • v := by fun_prop
    exact h1.continuousAt.eventually_mem (hD.mem_nhds (by simpa using hv₀))
  have htime : (fderiv ℝ f v₀ v).2.1 = 0 := by
    have h1 : HasDerivAt (fun h : ℝ => (f (v₀ + h • v)).2.1) (fderiv ℝ f v₀ v).2.1 0 :=
      hline.snd.fst
    refine IsLocalMin.hasDerivAt_eq_zero (hDev.mono fun h hh => ?_) h1
    simp only [zero_smul, add_zero, hzero]
    exact (hkey _ hh).1
  -- the limit of the chords
  have hslope := hasDerivAt_iff_tendsto_slope_zero.1 hline
  simp only [zero_add, zero_smul, add_zero] at hslope
  have hkc : Continuous fun w : KAmb 2 => kMetric (-1) w := by
    simp only [kMetric, Causal.Flat.minkQ]; fun_prop
  have hl1 := (hkc.tendsto _).comp hslope
  have hτc : Continuous fun w : KAmb 2 => 32 * w.2.1 ^ 2 := by fun_prop
  have hl2 := (hτc.tendsto _).comp hslope
  have hsmall : ∀ᶠ h : ℝ in 𝓝 0, (f (v₀ + h • v)).2.1 < 1 / 4 := by
    have h1 : ContinuousAt (fun h : ℝ => (f (v₀ + h • v)).2.1) 0 := hline.continuousAt.snd.fst
    refine h1.eventually_lt continuousAt_const ?_
    simp only [zero_smul, add_zero, hzero]; norm_num
  have hle := le_of_tendsto_of_tendsto hl1 hl2 (by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hDev, mem_nhdsWithin_of_mem_nhds hsmall] with h hh hh'
    simp only [Function.comp, kMetric_neg_one_smul, Prod.smul_snd, Prod.smul_fst, Prod.snd_sub,
      Prod.fst_sub, hzero, sub_zero, smul_eq_mul, mul_pow]
    have := mul_le_mul_of_nonneg_left ((hkey _ hh).2 hh') (sq_nonneg h⁻¹)
    linarith)
  rw [htime] at hle
  have := hpos v₀ hv₀ v hv0
  norm_num at hle
  linarith

open HypPlaneCone in
/-- **Instance, on a rough surface that is not compact**: `ℝ × HypPlaneCone θ`, the static spacetime of
the hyperbolic plane with one cone point of any angle `θ > 0`, and `S` the graph of `min(d(·, b), 1)/2`,
`b` off the apex. All the hypotheses of `sides_and_graph` and `exists_nhds_isCauchySurface_particle` on `M`,
`A`, `C`, `S` hold; `S` is not compact, contains a point of the particle and is not a space-like surface of
record. In every open `O₀ ⊇ S` there is an `S' ≠ S` on or above `S` that satisfies the hypotheses of the
second theorem, and it is a Cauchy surface. -/
theorem exists_rough_instance (θ : ℝ) [Fact (0 < θ)] :
    let A := (selfConeStructure θ).fuchsK
    let C := Causal.staticCausality (HypPlaneCone θ)
    ∃ S : Set (ℝ × HypPlaneCone θ), T2Space (ℝ × HypPlaneCone θ) ∧
      SecondCountableTopology (ℝ × HypPlaneCone θ) ∧ A.IsParticleStructure ∧
      C.toPrecausality = A.precausality ∧ C.IsAchronal S ∧ C.IsCauchySurface S ∧
      ¬ A.IsSpacelikeSurface S ∧ ¬ IsCompact S ∧ (S ∩ A.sing).Nonempty ∧
      ∀ O₀, IsOpen O₀ → S ⊆ O₀ → ∃ S' P' F' : Set (ℝ × HypPlaneCone θ), S' ≠ S ∧ IsSided C S' P' F' ∧
        P' ∪ S' ∪ F' = univ ∧ S ⊆ P' ∪ S' ∧ (S ∪ C.Iplus ⊤ S) ∩ (P' ∪ S') ⊆ O₀ ∧
        C.IsCauchySurface S' := by
  intro A C
  have hM := isConeMetric_self θ
  have hA : A.IsParticleStructure := (selfConeStructure θ).fuchsK_isParticleStructure
  have hC : C.toPrecausality = A.precausality :=
    (selfConeStructure θ).toPrecausality_staticCausality hM
  obtain ⟨b, hb⟩ : ∃ b : HypPlaneCone θ, b ≠ apex := by
    refine ⟨polarHomeo.symm 1, fun h => ?_⟩
    have := congrArg polarHomeo h
    rw [Homeomorph.apply_symm_apply, polarHomeo_apex] at this
    exact one_ne_zero this
  set g : HypPlaneCone θ → ℝ := fun y => min (dist y b) 1 / 2 with hg
  have hgL : ∀ x y, |g x - g y| ≤ 1 / 2 * dist x y := fun x y => by
    have h1 := abs_min_sub_min_le_max (dist x b) 1 (dist y b) 1
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at h1
    have h2 := h1.trans (abs_dist_sub_le x y b)
    rw [hg, show min (dist x b) 1 / 2 - min (dist y b) 1 / 2 =
      1 / 2 * (min (dist x b) 1 - min (dist y b) 1) by ring, abs_mul, abs_of_pos (by norm_num)]
    linarith
  have hgB : ∀ x, |g x| ≤ 1 := fun x => by
    have h0 := le_min (dist_nonneg (x := x) (y := b)) zero_le_one
    have h1 := min_le_right (dist x b) 1
    rw [hg, abs_le]; constructor <;> simp only <;> linarith
  have hs := isSided_graph (by norm_num) hgL
  have hgc : Continuous g := by fun_prop
  refine ⟨{p | p.1 = g p.2}, inferInstance, inferInstance, hA, hC, hs.isAchronal,
    isCauchySurface_graph (by norm_num) hgL hgB, rough_graph θ hb, fun h => ?_,
    ⟨(g apex, apex), rfl, trivial, rfl⟩, fun O₀ hO hSO => ?_⟩
  · -- the projection of `S` is the whole plane
    have h1 := h.image (f := fun p : ℝ × HypPlaneCone θ => polarHomeo p.2) (by fun_prop)
    refine noncompact_univ ℂ (h1.of_isClosed_subset isClosed_univ fun w _ =>
      ⟨(g (polarHomeo.symm w), polarHomeo.symm w), rfl, polarHomeo.apply_symm_apply w⟩)
  · obtain ⟨g', ⟨k', hk', hg'⟩, hle, hlt, hin⟩ := exists_graph_push (by norm_num) hgL hO hSO b
    have hs' := isSided_graph hk' hg'
    have hu' : {p : ℝ × HypPlaneCone θ | p.1 < g' p.2} ∪ {p | p.1 = g' p.2} ∪ {p | g' p.2 < p.1} =
        univ := eq_univ_of_forall fun p => by
      rcases lt_trichotomy p.1 (g' p.2) with h | h | h
      exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h]
    have hreg : ∀ p : ℝ × HypPlaneCone θ, p ∈ {p | p.1 = g p.2} ∪ C.Iplus ⊤ {p | p.1 = g p.2} →
        g p.2 ≤ p.1 := by
      rintro p (hp | ⟨q, hq, hqp⟩)
      · exact le_of_eq (Eq.symm hp)
      · exact le_of_lt (hs.mem_future_of_lt hqp (Or.inl hq))
    refine ⟨_, _, _, fun h => ?_, hs', hu', fun p (hp : p.1 = g p.2) => ?_, fun p hp => ?_,
      isCauchySurface_graph hk' hg' (B := 2) fun x => ?_⟩
    · have h1 : ((g' b, b) : ℝ × HypPlaneCone θ) ∈ {p : ℝ × HypPlaneCone θ | p.1 = g p.2} := h ▸ rfl
      exact hlt.ne' h1
    · rcases (hp ▸ (hle p.2).1 : p.1 ≤ g' p.2).lt_or_eq with h | h
      exacts [Or.inl h, Or.inr h]
    · exact hin p (hreg p hp.1) (hp.2.elim (fun h => le_of_lt h) fun h => le_of_eq h)
    · have h1 := abs_le.1 (hgB x)
      have h2 := hle x
      exact abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

/-- **Instance of the push-offs**, not compact, at a point of the particle: `ℝ × HypPlaneCone θ`, `θ > 0`,
the level `{t = 0}`. In every open `O` that contains it there are two disjoint Cauchy surfaces of record,
one strictly before it and one strictly after. -/
theorem exists_slicePushOff_isCauchySurfaceFor_instance (θ : ℝ) [Fact (0 < θ)]
    {O : Set (ℝ × HypPlaneCone θ)} (hO : IsOpen O) (hSO : {x : ℝ × HypPlaneCone θ | x.1 = 0} ⊆ O) :
    let A := (HypPlaneCone.selfConeStructure θ).fuchsK
    let C := Causal.staticCausality (HypPlaneCone θ)
    let S₀ : Set (ℝ × HypPlaneCone θ) := {x | x.1 = 0}
    A.IsCauchySurfaceFor C S₀ ∧ ∃ Sm Sp, A.IsCauchySurfaceFor C Sm ∧ A.IsCauchySurfaceFor C Sp ∧
      Sm ⊆ O ∧ Sp ⊆ O ∧ Disjoint S₀ Sp ∧ Disjoint Sm S₀ ∧ Disjoint Sm Sp ∧
      Sm ⊆ C.Iminus ⊤ S₀ ∧ S₀ ⊆ C.Iminus ⊤ Sp := by
  intro A C S₀
  obtain ⟨-, hA, hS, -, hcc, -, hp, -⟩ :=
    GX.SlicePushOffSeq.exists_slicePushOff_of_countable_components_instance θ
  haveI := hcc
  obtain ⟨X, _, _, _, e, ν, w₀, f, ρ, ε₀, -, -, -, -, -, hε₀, -, hall⟩ :=
    exists_slicePushOff_isCauchySurfaceFor hA hS hO hSO hp
  obtain ⟨Sm, Sp, ⟨h1, h2⟩, ⟨-, -, h3, h4, -, -, h5, h6, h7, h8, h9⟩, -⟩ := hall ε₀ hε₀ le_rfl
  exact ⟨hS, Sm, Sp, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end Instance

end GX.CauchyTrap
