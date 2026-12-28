import Causal.Cone.Step.FutureSet
import Causal.Properties
import Causal.GlobalHyperbolicity

/-!
# Step functions that vanish on a compact set, strict on another

Target `T-cone-step-function`, the form asked by `T-cone-smooth-cauchy-time`. No label of ETT is certified. Compare
Bernard–Suhr, arXiv 1512.08410, § 5.3–5.4, where these functions come from Conley theory.

`Q` is a cone pair whose relation `≤` is closed in `M × M` (it is when `Q` is hyperbolic), and `C` a closed cone field inside the
open field of `Q`: `Q` is an enlargement of `C` with its closed hull. `K` is compact. `J^±` are those of `Q`.

* `exists_step_off_past`: `x ∉ J⁻(K)`. There is `F : M → [0, 1]`, `C^n`, `dF ≥ 0` on `C`, `F = 0` on `K`, `dF > 0` on
  `C(x)`. The set used is `I⁺(q)`, `x ≪ q`, `q` near `x`.
* `exists_step_off_future`: the same for `x ∉ J⁺(K)`, with values in `[-1, 0]`: the reversed cones, and minus the function.
* **`exists_rising_off_hull`**: `L` compact, without point in `J⁺(K) ∩ J⁻(K)`. There is `T : M → ℝ`, `C^n`, `dT ≥ 0` on `C`
  everywhere, `T = 0` on `K`, and `dT(v) > 0` for `v ∈ C(x)`, `x ∈ L`. With `K = K_{i-2}` and `L = K_i` less the interior of
  `K_{i-1}`, this is the piece `T_i`.

At the points considered `Q` is asked not to be singular, to have a timelike vector, and `≤` to be antisymmetric. When `C` has empty cones, take for `L` its points where
`C` is not empty: `Q` has a timelike vector there, and nothing is asked of `dT` elsewhere.

## SCOPE (disclosed)

* `≤` closed is a hypothesis: it follows from hyperbolicity (`T-cone-hyperbolic`), not from this file.
* The Cauchy time function is not here but in `Causal.Cone.Time.Steep` and `Causal.Cone.Time.Cauchy`: `K i` a compact exhaustion with `J⁺(K i) ∩ J⁻(K i)` in the interior of `K (i+1)`, `T i` for `K = K (i-2)`, empty if `i < 2`, and `L = K i` less the interior of `K (i-1)`,
  `T = Σ a i · T i`, locally finite since `T i = 0` on `K (i-2)`. `T` is unbounded along the inextensible curves because the `a i` are chosen, by `exists_mul_of_incAt_compact`, so that `dT ≥ |dρ|` on `C`, `ρ` a proper
  function given beforehand; `T i` alone gives no such thing. `ρ` is `exists_contMDiff_isProperMap`.
* No Lorentzian metric, no Riemannian metric.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {C : ClosedConeField E M} {Q : ConePair E M} {n : ℕ∞ω}

namespace ConePair

/-- Where `≤` is antisymmetric and the open cone is not empty, no singular point: `x ≪ x` is false. -/
theorem not_lt_self [FiniteDimensional ℝ E] {x : M} (hne : (coneAt Q.timelike.carrier x).Nonempty)
    (hreg : IsRegularCone (coneAt Q.causal.carrier x))
    (hanti : ∀ y, Q.causality.le ⊤ x y → Q.causality.le ⊤ y x → x = y) : ¬ Q.causality.lt ⊤ x x := by
  intro hxx
  obtain ⟨v, hv⟩ := hne
  haveI : Nontrivial E := ⟨⟨(v : E), 0, fun h0 ↦ hreg.zero_notMem ((show v = 0 from h0) ▸ Q.subset hv)⟩⟩
  have ho : IsOpen ({x} : Set M) := by
    rw [show ({x} : Set M) = {y | Q.causality.lt ⊤ x y} ∩ {y | Q.causality.lt ⊤ y x} from Subset.antisymm
      (singleton_subset_iff.2 ⟨hxx, hxx⟩)
      fun y hy ↦ (hanti y (Q.causality.le_of_lt hy.1) (Q.causality.le_of_lt hy.2)).symm]
    exact (Q.causality.isOpen_lt_right ⊤ x).inter (Q.causality.isOpen_lt_left ⊤ x)
  have h1 := (chartAt E x).isOpen_image_of_subset_source ho (singleton_subset_iff.2 (mem_chart_source E x))
  rw [image_singleton] at h1
  haveI := Module.punctured_nhds_neBot ℝ E (chartAt E x x)
  exact not_isOpen_singleton _ h1

/-- `x` is in the closure of its chronological future when it has a timelike vector. -/
theorem mem_closure_future {x : M} (hne : (coneAt Q.timelike.carrier x).Nonempty) :
    x ∈ closure {y | Q.causality.lt ⊤ x y} := by
  rw [mem_closure_iff_nhds]
  intro N hN
  obtain ⟨-, -, b, hb, -, h⟩ := exists_lt_lt hne (U := ⊤) trivial hN
  exact ⟨b, hb, h⟩

end ConePair

variable [FiniteDimensional ℝ E] [T2Space M] [ParacompactSpace M] [IsManifold 𝓘(ℝ, E) n M]

/-- **A step that vanishes on a compact set `K`, strict at `x ∉ J⁻(K)`.** -/
theorem exists_step_off_past (hn1 : 1 ≤ n) (hn : n ≤ ∞) (hCQ : C.carrier ⊆ Q.timelike.carrier)
    (hcl : IsClosed {z : M × M | Q.causality.le ⊤ z.1 z.2}) {K : Set M} (hK : IsCompact K) {x : M}
    (hx : x ∉ Q.causality.Jminus ⊤ K) (hne : (coneAt Q.timelike.carrier x).Nonempty)
    (hreg : IsRegularCone (coneAt Q.causal.carrier x))
    (hanti : ∀ y, Q.causality.le ⊤ x y → Q.causality.le ⊤ y x → x = y) :
    ∃ F : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n F ∧ (∀ z, F z ∈ Icc (0 : ℝ) 1) ∧ (∀ z ∈ K, F z = 0) ∧
      (∀ z, NondecAt C F z) ∧ IncAt C F x := by
  have hO : (Q.causality.Jminus ⊤ K)ᶜ ∈ 𝓝 x := (Q.causality.isClosed_Jminus_of_isCompact hcl hK).isOpen_compl.mem_nhds hx
  have hKJ : K ⊆ Q.causality.Jminus ⊤ K := fun k hk ↦ ⟨k, hk, Q.causality.le_refl trivial⟩
  obtain ⟨V, hV, h⟩ := exists_step_strict (n := n) (C := C) (Ω := Q.timelike) hn1 hn (x := x) (fun v hv ↦ hCQ hv)
    (hreg.mono fun v hv ↦ Q.subset (hCQ hv)) hO
  obtain ⟨-, -, q, hqV, -, hxq⟩ := ConePair.exists_lt_lt hne (U := ⊤) trivial hV
  have hqne : (coneAt Q.timelike.carrier q).Nonempty := by
    by_contra h0
    exact ConePair.not_lt_of_coneAt_eq_empty_right (not_nonempty_iff_eq_empty.1 h0) hxq
  set A : Set M := {y | Q.causality.lt ⊤ q y} with hA
  have hcA : closure A ⊆ {y | Q.causality.le ⊤ q y} := closure_minimal (fun y hy ↦ Q.causality.le_of_lt hy)
    (hcl.preimage (Continuous.prodMk_right q))
  have hxA : x ∉ closure A := fun hxA ↦ by
    have := hanti q (Q.causality.le_of_lt hxq) (hcA hxA)
    subst this
    exact ConePair.not_lt_self hne hreg hanti hxq
  have hAK : closure A ⊆ Kᶜ := fun y hy hyK ↦
    hx ⟨y, hyK, Q.causality.le_trans (Q.causality.le_of_lt hxq) (hcA hy)⟩
  obtain ⟨F, h1, h2, -, h4, h5, h6⟩ := h A (fun a ha y hy ↦ Q.causality.lt_trans ha hy)
    ⟨q, hqV, ConePair.mem_closure_future hqne⟩ hxA (fun p _ v hv ↦ hCQ hv) Kᶜ hK.isClosed.isOpen_compl
    (frontier_subset_closure.trans hAK) (compl_subset_compl.2 hKJ)
  exact ⟨F, h1, h2, fun z hz ↦ h4 z (fun hzA ↦ hAK (subset_closure hzA) hz) fun h ↦ h hz, h5, h6⟩

/-- **The same for `x ∉ J⁺(K)`**, by time reversal; the values are in `[-1, 0]`. -/
theorem exists_step_off_future (hn1 : 1 ≤ n) (hn : n ≤ ∞) (hCQ : C.carrier ⊆ Q.timelike.carrier)
    (hcl : IsClosed {z : M × M | Q.causality.le ⊤ z.1 z.2}) {K : Set M} (hK : IsCompact K) {x : M}
    (hx : x ∉ Q.causality.Jplus ⊤ K) (hne : (coneAt Q.timelike.carrier x).Nonempty)
    (hreg : IsRegularCone (coneAt Q.causal.carrier x))
    (hanti : ∀ y, Q.causality.le ⊤ x y → Q.causality.le ⊤ y x → x = y) :
    ∃ F : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n F ∧ (∀ z, F z ∈ Icc (-1 : ℝ) 0) ∧ (∀ z ∈ K, F z = 0) ∧
      (∀ z, NondecAt C F z) ∧ IncAt C F x := by
  have hle : ∀ a b, Q.reverse.causality.le ⊤ a b ↔ Q.causality.le ⊤ b a := fun a b ↦ by
    rw [ConePair.reverse_causality]; rfl
  have hne' : (coneAt Q.reverse.timelike.carrier x).Nonempty := by
    obtain ⟨v, hv⟩ := hne
    refine ⟨-v, ?_⟩
    change - -v ∈ coneAt Q.timelike.carrier x
    rwa [neg_neg]
  have hreg' : IsRegularCone (coneAt Q.reverse.causal.carrier x) := by
    obtain ⟨p, hp⟩ := hreg
    exact ⟨-p, fun v hv ↦ by simpa using hp (-v) hv⟩
  obtain ⟨F, h1, h2, h3, h4, h5⟩ := exists_step_off_past (n := n) (C := C.reverse) (Q := Q.reverse) hn1 hn
    (preimage_mono hCQ) (by simp only [hle]; exact hcl.preimage continuous_swap) hK (x := x)
    (fun ⟨k, hk, h⟩ ↦ hx ⟨k, hk, (hle _ _).1 h⟩) hne' hreg' fun y h h' ↦ hanti y ((hle _ _).1 h') ((hle _ _).1 h)
  have hd : ∀ z, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) F z := fun z ↦
    (h1 z).mdifferentiableAt (zero_lt_one.trans_le hn1).ne'
  exact ⟨fun z ↦ -F z, h1.neg, fun z ↦ ⟨neg_le_neg (h2 z).2, neg_nonpos.2 (h2 z).1⟩, fun z hz ↦ by simp only [h3 z hz, neg_zero],
    fun z ↦ (nondecAt_reverse_iff (hd z)).1 (h4 z), (incAt_reverse_iff (hd x)).1 h5⟩

/-- **The piece of a Cauchy time function.** `C` is inside the open field of `Q`, `≤` of `Q` is closed and antisymmetric. `K` and
`L` are compact, no point of `L` is both after and before `K`, and at the points of `L` the pair `Q` has a timelike vector
and is not singular. There is `T : M → ℝ`, of the class of `M` up to `C^∞`, with `dT ≥ 0` on `C` everywhere, `T = 0` on `K`
and `dT(v) > 0` for every `v ∈ C(x)`, `x ∈ L`. -/
theorem exists_rising_off_hull (hn1 : 1 ≤ n) (hn : n ≤ ∞) (hCQ : C.carrier ⊆ Q.timelike.carrier)
    (hcl : IsClosed {z : M × M | Q.causality.le ⊤ z.1 z.2}) (hcaus : Q.causality.IsCausal) {K L : Set M}
    (hK : IsCompact K) (hL : IsCompact L) (hKL : Disjoint L (Q.causality.Jplus ⊤ K ∩ Q.causality.Jminus ⊤ K))
    (hne : ∀ x ∈ L, (coneAt Q.timelike.carrier x).Nonempty) (hreg : ∀ x ∈ L, IsRegularCone (coneAt Q.causal.carrier x)) :
    ∃ T : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n T ∧ (∀ z, NondecAt C T z) ∧ (∀ z ∈ K, T z = 0) ∧
      ∀ x ∈ L, IncAt C T x := by
  have hd : ∀ {f : M → ℝ}, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n f → ∀ z, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f z :=
    fun hf z ↦ (hf z).mdifferentiableAt (zero_lt_one.trans_le hn1).ne'
  refine hL.induction_on (p := fun s ↦ ∃ T : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n T ∧ (∀ z, NondecAt C T z) ∧
    (∀ z ∈ K, T z = 0) ∧ ∀ x ∈ s, IncAt C T x) ?_ ?_ ?_ ?_
  · exact ⟨fun _ ↦ 0, contMDiff_const, fun _ ↦ nondecAt_const 0, fun _ _ ↦ rfl, by simp⟩
  · rintro s t hst ⟨T, h1, h2, h3, h4⟩
    exact ⟨T, h1, h2, h3, fun x hx ↦ h4 x (hst hx)⟩
  · rintro s t ⟨T, h1, h2, h3, h4⟩ ⟨T', h1', h2', h3', h4'⟩
    refine ⟨fun z ↦ T z + T' z, h1.add h1', fun z ↦ (h2 z).add (h2' z) (hd h1 z) (hd h1' z),
      fun z hz ↦ by simp only [h3 z hz, h3' z hz, add_zero], ?_⟩
    rintro x (hx | hx)
    exacts [(h4 x hx).add_nondecAt (h2' x) (hd h1 x) (hd h1' x), (h2 x).add_incAt (h4' x hx) (hd h1 x) (hd h1' x)]
  · intro x hx
    have key : ∃ T : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n T ∧ (∀ z, NondecAt C T z) ∧ (∀ z ∈ K, T z = 0) ∧
        IncAt C T x := by
      by_cases h : x ∈ Q.causality.Jminus ⊤ K
      · obtain ⟨F, h1, -, h3, h4, h5⟩ := exists_step_off_future (n := n) hn1 hn hCQ hcl hK
          (fun h' ↦ disjoint_left.1 hKL hx ⟨h', h⟩) (hne x hx) (hreg x hx) fun y ↦ @hcaus x y
        exact ⟨F, h1, h4, h3, h5⟩
      · obtain ⟨F, h1, -, h3, h4, h5⟩ := exists_step_off_past (n := n) hn1 hn hCQ hcl hK h (hne x hx) (hreg x hx)
          fun y ↦ @hcaus x y
        exact ⟨F, h1, h4, h3, h5⟩
    obtain ⟨T, h1, h2, h3, h4⟩ := key
    exact ⟨{z | IncAt C T z}, mem_nhdsWithin_of_mem_nhds ((isOpen_setOf_incAt C (h1.of_le hn1)).mem_nhds h4),
      T, h1, h2, h3, fun z hz ↦ hz⟩

end Causal
