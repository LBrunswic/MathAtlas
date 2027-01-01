import GX.BTZ.EGeZeroBridge
import Causal.Remarks.SingularRowsGeroch
import Causal.SCOpenWithoutTarentin

/-!
# btz § 1.3.2 and § 2: causal curves, `I^±` and the complement of the BTZ lines in an `𝔼_{≥0}`-manifold

Target `T-btz-egezero-causality` (`roadmap/roadmap.toml`). `papers/btz/legacy/labeled/BTZ_1.tex`. **0 `sorry`**, standard axioms, no added
hypothesis. The three rows are proved for every `𝔼_{≥0}`-manifold, massive particles included, not only for `𝔼_0`-manifolds.

* **`btzprop:FZenon_injectif`** — l.576–579: `btzprop_FZenon_injectif`; with the words of l.225, `btzprop_FZenon_injectif_printed`.
* **`btzrem:reg_GH`** — l.594–595: `btzrem_reg_GH`, « globally hyperbolic » being read as in the proof, l.597 (SCOPE, DEC-358).
* **`btzlem:past_BTZ`** — l.535–541: `btzlem_past_BTZ`, both items. « reg(c) » of l.539 is a misprint for the non BTZ part `reg_{>0}(c)` (DEC-391); the
  word read as the regular points of `c` makes the sentence false (`exists_curve_reg_disconnected`).

> Let $M$ a $\mass{\geq0}$-manifold then a connected component of $\sing(M)$ is an inextendible causal curve; every causal curve $c$ of $M$
> decomposes into its BTZ part and its non BTZ part $c=\sing_0(c)\cup \reg_{>0}(c)$. Furthermore, $\sing_0(c)$ and $\reg(c)$ are connected
> causal curves and $\forall x\in \Reg_{>0}(c),\quad \sing_0(c) \subset J^-(x).$ (l.536–539)
>
> Let $M$ be a $\mass{\geq0}$-manifold. If $M$ is strongly causal, then the maps $x\mapsto I^+(x)$, $M\to\mathcal{P}(M)$, and
> $x\mapsto I^-(x)$, $M\setminus\sing_0(M)\to\mathcal{P}(M)$, are injective. (l.576–578)
>
> Let $N$ be a globally hyperbolic $\mass{\geq0}$-manifold, the complement of the BTZ lines $\reg_{>0}(N)$ is globally hyperbolic. (l.594)

**The proofs.** `singularFlatAxioms`: by the dictionary `GX.EGeZeroBridge.isSpacetime_iff`, lean-causal's theorem that every
`𝔼_{≥0}`-manifold satisfies `SingularFlatAxioms` holds with the `sing_α(M)` of lean-gx. From it come the injectivity of `I^±`, the
decomposition of a causal curve, the lines of each `sing_α(M)`, and the global hyperbolicity of `M ∖ sing_0(M)`
(`GX.E0AbsMax.globallyHyperbolicOn_reg`). For the first item one lemma more: the type is locally constant on `sing(M)`, so a component
of `sing(M)` is a component of one `sing_α(M)` (`connectedComponentIn_sing`).

## Hypothesis checklist

| paper | here |
|---|---|
| `𝔼_{≥0}`-manifold: Hausdorff, second countable, each singular point of a type `α ≥ 0` (l.261–273) | ✓ `GX.EGeZeroBridge.IsSpacetime`; not asked connected; ⚠ reading: « embeds » (l.271) is « embeds as an open subset » (DEC-350) |
| its causal structure, « there exists a unique » (l.528) | ✓ `C`, the natural one, unique by `GX.EGeZeroBridge.existsUnique_isNatural` |
| `sing(M)`, `sing_0(M)` | ✓ `Sing`, `GX.SingSubmanifold.singType M 0` (DEC-355 (a)) |
| `reg_{>0}(M)`, « of type β ∈ B » (l.273) | ✓ `regType M {β \| 0 < β}`; it is `M ∖ sing_0(M)` (`regType_pos_eq`) |
| « every causal curve » | ✓ over any interval, future or past, constant pieces allowed (DEC-6) |
| « inextendible » | ✓ `Inextensible`: no causal curve strictly extends it (DEC-11, DEC-13) |
| `M` strongly causal: a basis of causally convex domains (l.225) | ✓ small causally convex neighbourhoods, open or not (`StronglyCausal`, DEC-7); for an `𝔼_{≥0}`-manifold the same as l.225, « domain » being open connected (`stronglyCausal_iff_basis`) |
| `N` globally hyperbolic | ⚠ reading, l.597: `≤` is an order and the `J⁺(p) ∩ J⁻(q)` are compact (`GloballyHyperbolic`), DEC-358 |

## SCOPE (disclosed)

* **Global hyperbolicity.** L.224 defines it by a hypersurface that each inextendible causal curve meets once; the proof (l.597) replaces
  this, « by Geroch Theorem », by the condition used here. For an `𝔼_{≥0}`-manifold this condition gives a Cauchy surface; so the conclusion of
  `btzrem_reg_GH` is proved in the two senses, the second for a Cauchy surface as a set (`IsCauchySurface`), its being a hypersurface not
  proved here. For the hypothesis in the sense of l.224 one needs the converse, that an `𝔼_{≥0}`-manifold with a Cauchy surface has compact
  `J⁺(p) ∩ J⁻(q)`: it is proved, with no `sorry`, in the scaffold of lean-causal (`Causal.SingularBTZMaximalPaper.gh_iff`), on files
  that wait on OQ-202.
* **« `sing_0(c)` and `reg(c)` are connected causal curves »**: each, when it is not empty, is connected and is `c` restricted to a smaller interval.
  The interval can be one point, when `c` leaves a BTZ line at its first point; a curve is allowed to be constant, so this is a causal curve.
* A connected component of `sing(M)` can be a circle when `M` is not causal; « causal curve » is then a curve `ℝ → M` that goes round. When `M` is
  causal the curve is a closed embedding of `ℝ` (`exists_line`).
* The text around l.573 says that `x ↦ I⁻(x)` is not injective on `M` as soon as there is a BTZ point: `exists_Iminus_eq`.
* The manifold of the instance, `𝔼_α ⊔ 𝔼_0`, is not connected.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal as pinned in `lake-manifest.json`.
-/

namespace GX

open Set Filter Topology Function TopologicalSpace
open scoped Real

namespace EGeZeroCausality

open EGeZeroBridge IsomFamily SingSubmanifold

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2

/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

universe u

attribute [local instance] causalStr

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}

/-! ## 1. The causal facts, and `reg_B(M)` -/

/-- **Every `𝔼_{≥0}`-manifold satisfies lean-causal's `SingularFlatAxioms`**, with the `sing_α(M)` of lean-gx. -/
theorem singularFlatAxioms (h : IsSpacetime C) : C.SingularFlatAxioms (singType M) := by
  obtain ⟨h1, h2, -, h4, h5⟩ := isSpacetime_iff.1 h
  rw [show singType M = Causal.SFALocal.sing M from funext singType_eq_sing]
  exact Causal.SFAManifolds.singularFlatAxioms h4 h5

variable (M) in
/-- **`reg_B(M)`**, « `{x ∈ M of type β ∈ B}` » (`BTZ_1.tex:273`). -/
def regType (B : Set ℝ) : Set M := {x | ∃ β ∈ B, BTZType.HasType β x}

/-- **`reg_{>0}(M)` is the complement of the BTZ points**, as l.594 says: a regular point has type `2π`, and a singular point has one type. -/
theorem regType_pos_eq (hM : IsEGeZeroManifold M) : regType M {β | 0 < β} = (singType M 0)ᶜ := by
  haveI := hM.locallyConnectedSpace
  ext x
  constructor
  · rintro ⟨β, hβ, h⟩ hx
    exact (ne_of_gt hβ) (h.unique hx.1 hx.2)
  · intro hx
    by_cases hxR : x ∈ Reg 𝐆 𝐗 M
    · obtain ⟨e, he, hxe⟩ := exists_isEChart_of_mem_reg hxR
      exact ⟨2 * π, Real.two_pi_pos, hasType_of_isEChart he hxe⟩
    · obtain ⟨α, hα, h⟩ := hM x hxR
      rcases (show 0 ≤ α from hα).lt_or_eq with h0 | rfl
      · exact ⟨α, h0, h⟩
      · exact absurd ⟨hxR, h⟩ hx

/-! ## 2. `btzlem:past_BTZ`, the connected components of `sing(M)` -/

/-- **A connected component of `sing(M)` is a connected component of one `sing_α(M)`**: the type is locally constant on `sing(M)`. -/
theorem connectedComponentIn_sing (hM : IsEGeZeroManifold M) {α : ℝ} {p : M} (hp : p ∈ singType M α) :
    connectedComponentIn (Sing 𝐆 𝐗 M) p = connectedComponentIn (singType M α) p := by
  refine Subset.antisymm ?_ (connectedComponentIn_mono p fun x hx => hx.1)
  set K := connectedComponentIn (Sing 𝐆 𝐗 M) p
  have hK : K ⊆ Sing 𝐆 𝐗 M := connectedComponentIn_subset _ _
  have hpK : p ∈ K := mem_connectedComponentIn hp.1
  set U : Set M := interior {y | y ∈ singType M α ↔ y ∈ Sing 𝐆 𝐗 M}
  have hUi : ∀ y ∈ U, (y ∈ singType M α ↔ y ∈ Sing 𝐆 𝐗 M) := fun y hy =>
    mem_setOf_eq ▸ (interior_subset : U ⊆ {y | y ∈ singType M α ↔ y ∈ Sing 𝐆 𝐗 M}) hy
  have hU : ∀ y ∈ singType M α, y ∈ U := fun y hy => mem_interior_iff_mem_nhds.2 (eventually_mem_singType_iff hM hy)
  have hsub : K ⊆ U := by
    rcases isPreconnected_iff_subset_of_disjoint.1 isPreconnected_connectedComponentIn U (singType M α)ᶜ isOpen_interior
      (isClosed_singType hM α).isOpen_compl (fun y _ => (em (y ∈ singType M α)).imp (hU y) id)
      (eq_empty_of_forall_notMem fun y hy => hy.2.2 ((hUi y hy.2.1).2 (hK hy.1))) with h | h
    · exact h
    · exact absurd hp (h hpK)
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hpK
    fun y hy => (hUi y (hsub hy)).2 (hK hy)

/-- **The singular line through a singular point**: an inextensible causal curve `γ : ℝ → M` whose image is the connected component of `sing(M)`;
a closed embedding when `M` is causal. -/
theorem exists_line (h : IsSpacetime C) {p : M} (hp : p ∈ Sing 𝐆 𝐗 M) :
    ∃ γ : ℝ → M, γ 0 = p ∧ (C.IsCausal → IsClosedEmbedding γ) ∧ C.Inextensible ⊤ univ γ ∧ range γ = connectedComponentIn (Sing 𝐆 𝐗 M) p := by
  obtain ⟨α, hα, hpα⟩ := h.isEManifold p hp
  have hp' : p ∈ singType M α := ⟨hp, hpα⟩
  rw [connectedComponentIn_sing h.isEManifold hp']
  rcases (show 0 ≤ α from hα).lt_or_eq with h0 | rfl
  · obtain ⟨γ, h1, h2, h3, -, h4⟩ := (singularFlatAxioms h).massive_line α h0 p hp'
    exact ⟨γ, h1, h2, h3, h4⟩
  · exact (singularFlatAxioms h).line p hp'

/-! ## 3. `btzlem:past_BTZ`, the decomposition of a causal curve -/

omit [SingularGXStructure 𝐆 𝐗 M] in
/-- A causal curve restricted to a smaller interval. -/
theorem causalCurveIn_mono {I J : Set ℝ} {c : ℝ → M} (hc : C.CausalCurveIn ⊤ I c) (hJI : J ⊆ I) (hJ : J.Nonempty) (hJc : J.OrdConnected) :
    C.CausalCurveIn ⊤ J c :=
  ⟨hJ, hJc, fun a ha b hb => hc.curve a (hJI ha) b (hJI hb)⟩

/-- The decomposition for a future causal curve. -/
theorem past_BTZ_future (h : IsSpacetime C) {I : Set ℝ} {c : ℝ → M} (hc : C.CausalCurveIn ⊤ I c) :
    c '' I = (c '' I ∩ singType M 0) ∪ (c '' I ∩ regType M {β | 0 < β}) ∧
    ((c '' I ∩ singType M 0).Nonempty → IsConnected (c '' I ∩ singType M 0) ∧
      ∃ J ⊆ I, C.CausalCurveIn ⊤ J c ∧ c '' J = c '' I ∩ singType M 0) ∧
    ((c '' I ∩ regType M {β | 0 < β}).Nonempty → IsConnected (c '' I ∩ regType M {β | 0 < β}) ∧
      ∃ J ⊆ I, C.CausalCurveIn ⊤ J c ∧ c '' J = c '' I ∩ regType M {β | 0 < β}) ∧
    ∀ x ∈ c '' I ∩ regType M {β | 0 < β}, c '' I ∩ singType M 0 ⊆ C.Jminus ⊤ {x} := by
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := (singularFlatAxioms h).past_BTZ_b hc
  rw [regType_pos_eq h.isEManifold, ← sdiff_eq]
  refine ⟨h2, fun hne => ⟨⟨hne, h3⟩, I ∩ c ⁻¹' singType M 0, inter_subset_left, causalCurveIn_mono hc inter_subset_left ?_ ?_,
    image_inter_preimage _ _ _⟩, fun hne => ⟨⟨hne, h4⟩, I \ c ⁻¹' singType M 0, sdiff_subset, causalCurveIn_mono hc sdiff_subset ?_ ?_, ?_⟩,
    fun x hx y hy => Causal.Precausality.mem_Jminus_singleton.2 (h6 y hy x hx)⟩
  · obtain ⟨_, ⟨t, ht, rfl⟩, hx⟩ := hne; exact ⟨t, ht, hx⟩
  · exact ⟨fun a ha b hb t ht => ⟨hc.ordConnected.out ha.1 hb.1 ht, h1 b hb.1 t (hc.ordConnected.out ha.1 hb.1 ht) ht.2 hb.2⟩⟩
  · obtain ⟨_, ⟨t, ht, rfl⟩, hx⟩ := hne; exact ⟨t, ht, hx⟩
  · exact ⟨fun a ha b hb t ht => ⟨hc.ordConnected.out ha.1 hb.1 ht, fun h' => ha.2 (h1 t (hc.ordConnected.out ha.1 hb.1 ht) a ha.1 ht.1 h')⟩⟩
  · rw [sdiff_eq, ← preimage_compl, image_inter_preimage, sdiff_eq]

/-- `btzlem:past_BTZ` (`BTZ_1.tex:535–541`), both items, for every `𝔼_{≥0}`-manifold `M`: a connected component of `sing(M)` is an inextendible
causal curve; every causal curve `c`, future or past, is `sing_0(c) ∪ reg_{>0}(c)`, each of the two, when not empty, is connected and is `c`
restricted to an interval, and `sing_0(c) ⊆ J⁻(x)` for every `x` of `reg_{>0}(c)`. -/
theorem btzlem_past_BTZ (h : IsSpacetime C) :
    (∀ p ∈ Sing 𝐆 𝐗 M, ∃ γ : ℝ → M, C.Inextensible ⊤ univ γ ∧ range γ = connectedComponentIn (Sing 𝐆 𝐗 M) p) ∧
    ∀ D : Causal.Causality M, D = C ∨ D = C.dual → ∀ (I : Set ℝ) (c : ℝ → M), D.CausalCurveIn ⊤ I c →
      c '' I = (c '' I ∩ singType M 0) ∪ (c '' I ∩ regType M {β | 0 < β}) ∧
      ((c '' I ∩ singType M 0).Nonempty → IsConnected (c '' I ∩ singType M 0) ∧
        ∃ J ⊆ I, D.CausalCurveIn ⊤ J c ∧ c '' J = c '' I ∩ singType M 0) ∧
      ((c '' I ∩ regType M {β | 0 < β}).Nonempty → IsConnected (c '' I ∩ regType M {β | 0 < β}) ∧
        ∃ J ⊆ I, D.CausalCurveIn ⊤ J c ∧ c '' J = c '' I ∩ regType M {β | 0 < β}) ∧
      ∀ x ∈ c '' I ∩ regType M {β | 0 < β}, c '' I ∩ singType M 0 ⊆ C.Jminus ⊤ {x} := by
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨γ, -, -, h1, h2⟩ := exists_line h hp; exact ⟨γ, h1, h2⟩
  · rintro D (rfl | rfl) I c hc
    · exact past_BTZ_future h hc
    · have hr : C.CausalCurveIn ⊤ (-I) (fun t => c (-t)) := hc.reverse
      have himg : ∀ J : Set ℝ, (fun t => c (-t)) '' (-J) = c '' J := fun J => by
        ext y
        constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨-t, ht, rfl⟩
        · rintro ⟨t, ht, rfl⟩; exact ⟨-t, by simpa using ht, by simp⟩
      have key : ∀ S : Set M, (∃ J ⊆ -I, C.CausalCurveIn ⊤ J (fun t => c (-t)) ∧ (fun t => c (-t)) '' J = S) →
          ∃ J ⊆ I, C.dual.CausalCurveIn ⊤ J c ∧ c '' J = S := by
        rintro S ⟨J, hJ, hJc, rfl⟩
        refine ⟨-J, fun t ht => by simpa using hJ ht, ?_, by rw [← himg, neg_neg]⟩
        simpa using hJc.reverse
      obtain ⟨h1, h2, h3, h4⟩ := past_BTZ_future h hr
      rw [himg] at h1 h2 h3 h4
      exact ⟨h1, fun hne => ⟨(h2 hne).1, key _ (h2 hne).2⟩, fun hne => ⟨(h3 hne).1, key _ (h3 hne).2⟩, h4⟩

/-- **With « reg(c) » of l.539 read as the regular points of `c`, the sentence is false**: in a globally hyperbolic `𝔼_{≥0}`-manifold, through each
massive point goes a future causal curve `c` such that `c ∩ reg(M)` is not connected. -/
theorem exists_curve_reg_disconnected (h : IsSpacetime C) (hG : C.GloballyHyperbolic) {α : ℝ} (hα : 0 < α) {p : M} (hp : p ∈ singType M α) :
    ∃ (I : Set ℝ) (c : ℝ → M), C.CausalCurveIn ⊤ I c ∧ p ∈ c '' I ∧ ¬ IsPreconnected (c '' I ∩ Reg 𝐆 𝐗 M) := by
  have hS := singularFlatAxioms h
  haveI := h.t2
  haveI := h.isEManifold.locallyConnectedSpace
  have hd : Dense (Reg 𝐆 𝐗 M) := (isPortly_reg 𝐆 𝐗 M).dense
  have hp0 : p ∉ singType M 0 := fun h0 => hα.ne' (hp.2.unique hp.1 h0.2)
  obtain ⟨x, hxp, hx⟩ := hd.inter_open_nonempty _ (C.isOpen_Iminus (U := ⊤) (A := {p}))
    (by simpa using (hS.mem_Zminus_iff p).2 hp0 univ univ_mem)
  obtain ⟨y, hpy, hy⟩ := hd.inter_open_nonempty _ (C.isOpen_Iplus (U := ⊤) (A := {p})) (by simpa using hS.mem_Zplus p univ univ_mem)
  have hxp := C.le_of_lt (Causal.Precausality.mem_Iminus_singleton.1 hxp)
  have hpy := C.le_of_lt (Causal.Precausality.mem_Iplus_singleton.1 hpy)
  obtain ⟨c₁, h1, h10, h11⟩ := (hS.causallyArcConnected ⊤ le_rfl x p).1.1 hxp
  obtain ⟨c₂, h2, h20, h21⟩ := (hS.causallyArcConnected ⊤ le_rfl p y).1.1 hpy
  obtain ⟨c, hc, hc0, hc1, hcp⟩ : ∃ c : ℝ → M, C.CausalCurveOn ⊤ c 0 2 ∧ c 0 = x ∧ c 2 = y ∧ c 1 = p := by
    have h2' : C.CausalCurveOn ⊤ (fun t => c₂ (1 * t + -1)) 1 2 :=
      Causal.CurveOn.comp_affine one_pos (by norm_num; exact h2)
    refine ⟨_, h1.concat C.isRelFamily_le h2' zero_le_one one_le_two (by norm_num [h11, h20]), ?_, ?_, ?_⟩
    · simp [h10]
    · norm_num [h21]
    · simp [h11]
  have hci : C.CausalCurveIn ⊤ (Icc 0 2) c := ⟨⟨0, by norm_num⟩, ordConnected_Icc, fun a ha b hb => hc.restrict ha.1 hb.2 le_rfl fun _ _ => trivial⟩
  refine ⟨Icc 0 2, c, hci, ⟨1, by norm_num, hcp⟩, fun hpre => ?_⟩
  obtain ⟨z, hz, hz1, hz2⟩ := isPreconnected_closed_iff.1 hpre _ _ (hG.isClosed_Jminus_singleton hS.tarentin p)
    (hG.isClosed_Jplus_singleton hS.tarentin p) (by
      rintro _ ⟨⟨t, ht, rfl⟩, -⟩
      rcases le_total t 1 with h | h
      · exact Or.inl (Causal.Precausality.mem_Jminus_singleton.2 (hcp ▸ hci.le_of_le ht (by norm_num) h))
      · exact Or.inr (Causal.Precausality.mem_Jplus_singleton.2 (hcp ▸ hci.le_of_le (by norm_num) ht h)))
    ⟨x, ⟨⟨0, by norm_num, hc0⟩, hx⟩, Causal.Precausality.mem_Jminus_singleton.2 hxp⟩
    ⟨y, ⟨⟨2, by norm_num, hc1⟩, hy⟩, Causal.Precausality.mem_Jplus_singleton.2 hpy⟩
  have hzp : z = p := hG.1 (Causal.Precausality.mem_Jminus_singleton.1 hz1) (Causal.Precausality.mem_Jplus_singleton.1 hz2)
  exact hp.1 (hzp ▸ hz.2)

/-! ## 4. `btzprop:FZenon_injectif` -/

/-- `btzprop:FZenon_injectif` (`BTZ_1.tex:576–579`): if the `𝔼_{≥0}`-manifold `M` is strongly causal, `x ↦ I⁺(x)` is injective on `M` and
`x ↦ I⁻(x)` is injective on `M ∖ sing_0(M)`. -/
theorem btzprop_FZenon_injectif (h : IsSpacetime C) (hs : C.StronglyCausal) :
    Injective (fun x : M => C.Iplus ⊤ {x}) ∧ Injective (fun x : ((singType M 0)ᶜ : Set M) => C.Iminus ⊤ {(x : M)}) := by
  haveI := h.t2
  have hS := singularFlatAxioms h
  exact ⟨fun x y hxy => C.Iplus_injOn_Zplus hs (hS.mem_Zplus x) (hS.mem_Zplus y) hxy, fun x y hxy =>
    Subtype.ext (C.Iminus_injOn_Zminus hs ((hS.mem_Zminus_iff x).2 x.2) ((hS.mem_Zminus_iff y).2 y.2) hxy)⟩

variable (C) in
/-- « Causally convex » in the words of l.225: every causal segment of `M` whose extremities are in `V` is in `V`. -/
def IsSegmentConvex (V : Set M) : Prop :=
  ∀ (c : ℝ → M) (a b : ℝ), a ≤ b → C.CausalCurveOn ⊤ c a b → c a ∈ V → c b ∈ V → c '' Icc a b ⊆ V

/-- **Strong causality in the words of l.225 gives `StronglyCausal`**: if every neighbourhood of every point contains an open
neighbourhood of the point that is causally convex, by causal segments. -/
theorem stronglyCausal_of_basis (h : IsSpacetime C) (hb : ∀ (p : M), ∀ U ∈ 𝓝 p, ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ IsSegmentConvex C V) :
    C.StronglyCausal := by
  intro p U hU
  obtain ⟨V, hV, hpV, hVU, hc⟩ := hb p U hU
  refine ⟨V, hV.mem_nhds hpV, hVU, fun _ _ => trivial, fun x hx y hy z hz => ?_⟩
  obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hz
  have hS := (singularFlatAxioms h).causallyArcConnected
  obtain ⟨c₁, hc1, h10, h11⟩ := (hS ⊤ le_rfl x z).1.1 h1
  obtain ⟨c₂, hc2, h20, h21⟩ := (hS ⊤ le_rfl z y).1.1 h2
  have h2' : C.CausalCurveOn ⊤ (fun t => c₂ (1 * t + -1)) 1 2 := Causal.CurveOn.comp_affine one_pos (by norm_num; exact hc2)
  refine hc _ 0 2 zero_le_two (hc1.concat C.isRelFamily_le h2' zero_le_one one_le_two (by norm_num [h11, h20])) ?_ ?_ ⟨1, by norm_num, ?_⟩
  · simpa [h10] using hx
  · norm_num [h21]; exact hy
  · simp [h11]

/-- `btzprop:FZenon_injectif`, with strong causality as printed at l.225: a basis of the topology made of causally convex open sets. -/
theorem btzprop_FZenon_injectif_printed (h : IsSpacetime C) {B : Set (Set M)} (hB : IsTopologicalBasis B) (hc : ∀ V ∈ B, IsSegmentConvex C V) :
    Injective (fun x : M => C.Iplus ⊤ {x}) ∧ Injective (fun x : ((singType M 0)ᶜ : Set M) => C.Iminus ⊤ {(x : M)}) :=
  btzprop_FZenon_injectif h (stronglyCausal_of_basis h fun p U hU => by
    obtain ⟨V, hV, hpV, hVU⟩ := hB.mem_nhds_iff.1 hU
    exact ⟨V, hB.isOpen hV, hpV, hVU, hc V hV⟩)

/-- **The two forms of strong causality agree** in an `𝔼_{≥0}`-manifold: `StronglyCausal` says that the open connected sets that are causally
convex, by causal segments, are a basis of the topology, as l.225. -/
theorem stronglyCausal_iff_basis (h : IsSpacetime C) :
    C.StronglyCausal ↔ IsTopologicalBasis {V : Set M | IsOpen V ∧ IsConnected V ∧ IsSegmentConvex C V} := by
  constructor
  · intro hs
    have hS := singularFlatAxioms h
    haveI := h.isEManifold.locallyConnectedSpace
    have ho : C.StronglyCausalOpen :=
      hs.stronglyCausalOpen_of_isOpen_Jplus_Jminus fun O => ⟨E0LM.sfa_isOpen_Jplus hS O.isOpen, E0LM.sfa_isOpen_Jminus hS O.isOpen⟩
    refine isTopologicalBasis_of_isOpen_of_nhds (fun V hV => hV.1) fun p U hpU hU => ?_
    obtain ⟨V, hpV, hVU, -, hc⟩ := ho p U (hU.mem_nhds hpU)
    refine ⟨connectedComponentIn V p, ⟨V.isOpen.connectedComponentIn, isConnected_connectedComponentIn_iff.2 hpV, ?_⟩,
      mem_connectedComponentIn hpV, (connectedComponentIn_subset _ _).trans hVU⟩
    intro c a b hab hcc ha hb
    have hsub : c '' Icc a b ⊆ V := by
      rintro _ ⟨t, ht, rfl⟩
      exact hc _ (connectedComponentIn_subset _ _ ha) _ (connectedComponentIn_subset _ _ hb)
        (Causal.Causality.mem_diamond.2 ⟨hcc.le_of_le le_rfl ht.1 ht.2, hcc.le_of_le ht.1 ht.2 le_rfl⟩)
    rw [connectedComponentIn_eq ha]
    exact (isPreconnected_Icc.image c (hcc.continuousOn C.isRelFamily_le)).subset_connectedComponentIn ⟨a, left_mem_Icc.2 hab, rfl⟩ hsub
  · intro hB
    refine stronglyCausal_of_basis h fun p U hU => ?_
    obtain ⟨V, hV, hpV, hVU⟩ := hB.mem_nhds_iff.1 hU
    exact ⟨V, hV.1, hpV, hVU, hV.2.2⟩

/-- **`x ↦ I⁻(x)` is not injective on the whole of `M` as soon as there is a BTZ point** (l.573): below it there is another BTZ point, and both
have an empty chronological past. -/
theorem exists_Iminus_eq (h : IsSpacetime C) {p : M} (hp : p ∈ singType M 0) :
    ∃ q ∈ singType M 0, q ≠ p ∧ C.Iminus ⊤ {q} = C.Iminus ⊤ {p} := by
  have hS := singularFlatAxioms h
  obtain ⟨⟨u, -, hu⟩, -⟩ := hS.singularPastAt p hp
  have hq := hS.mem_sing_zero_of_le hp (hu 0).1
  exact ⟨u 0, hq, (hu 0).2, by rw [hS.Iminus_eq_empty _ hq, hS.Iminus_eq_empty _ hp]⟩

/-! ## 5. `btzrem:reg_GH` -/

/-- A globally hyperbolic `𝔼_{≥0}`-manifold has a Cauchy surface, met once by each inextendible causal curve. -/
theorem exists_isCauchySurface (h : IsSpacetime C) (hG : C.GloballyHyperbolic) : ∃ S : Set M, C.IsCauchySurface S := by
  obtain ⟨h1, h2, -, h4, h5⟩ := isSpacetime_iff.1 h
  exact Causal.SingularRowsGeroch.geroch_sing_i_imp_iii h4 h5 hG

/-- `btzrem:reg_GH` (`BTZ_1.tex:594–595`): if the `𝔼_{≥0}`-manifold `N` is globally hyperbolic, so is the complement `R = reg_{>0}(N)` of the
BTZ lines, with its own causality. `R` is an `𝔼_{>0}`-manifold, `openCausality C R` is its natural causality, and `R` has a Cauchy surface. -/
theorem btzrem_reg_GH (h : IsSpacetime C) (hG : C.GloballyHyperbolic) {R : Opens M} (hR : (R : Set M) = regType M {β | 0 < β}) :
    (openCausality C R).GloballyHyperbolic ∧ IsSpacetime (openCausality C R) ∧ BTZType.IsEManifold R {β | 0 < β} ∧
      ∃ S : Set R, (openCausality C R).IsCauchySurface S := by
  have hS := singularFlatAxioms h
  have hR' : (R : Set M) = (singType M 0)ᶜ := hR.trans (regType_pos_eq h.isEManifold)
  have h1 : IsSpacetime (openCausality C R) := isSpacetime_opens h R (hS.causallyArcConnected.absolutelyMinimalOn_all R)
  have h2 : (openCausality C R).GloballyHyperbolic := Causal.Causality.globallyHyperbolic_toSubtype (E0AbsMax.globallyHyperbolicOn_reg hS hG hR')
  refine ⟨h2, h1, fun x hx => ?_, exists_isCauchySurface h1 h2⟩
  obtain ⟨α, hα, hxα⟩ := h1.isEManifold x hx
  rcases (show 0 ≤ α from hα).lt_or_eq with h0 | rfl
  · exact ⟨α, h0, hxα⟩
  · have h3 : (x : M) ∈ singType M 0 :=
      mem_singType_image (isAEMorphism_opensSingular_val R) R.isOpen.isOpenEmbedding_subtypeVal ⟨hx, hxα⟩
    have h4 : (x : M) ∈ (R : Set M) := x.2
    rw [hR'] at h4
    exact absurd h3 h4

/-- The open set of `btzrem_reg_GH` exists. -/
theorem exists_opens_regType (h : IsSpacetime C) : ∃ R : Opens M, (R : Set M) = regType M {β | 0 < β} :=
  ⟨⟨_, (isClosed_singType h.isEManifold 0).isOpen_compl⟩, (regType_pos_eq h.isEManifold).symm⟩

/-! ## 6. An instance -/

/-- A causal curve that leaves a BTZ line: its BTZ part and its non BTZ part are not empty. -/
theorem exists_curve_leaving (h : IsSpacetime C) {p : M} (hp : p ∈ singType M 0) :
    ∃ (I : Set ℝ) (c : ℝ → M), C.CausalCurveIn ⊤ I c ∧ (c '' I ∩ singType M 0).Nonempty ∧ (c '' I ∩ regType M {β | 0 < β}).Nonempty := by
  have hS := singularFlatAxioms h
  obtain ⟨q, hq, -⟩ := hS.mem_Zplus p univ univ_mem
  have hpq := Causal.Precausality.mem_Iplus_singleton.1 hq
  obtain ⟨c, hc, h0, h1⟩ := (hS.causallyArcConnected ⊤ le_rfl p q).1.1 (C.le_of_lt hpq)
  refine ⟨Icc 0 1, c, ⟨⟨0, by norm_num⟩, ordConnected_Icc, fun a ha b hb => hc.restrict ha.1 hb.2 le_rfl fun _ _ => trivial⟩,
    ⟨p, ⟨0, by norm_num, h0⟩, hp⟩,
    ⟨q, ⟨1, by norm_num, h1⟩, ?_⟩⟩
  rw [regType_pos_eq h.isEManifold]
  intro hq0
  have h2 : p ∈ C.Iminus ⊤ {q} := Causal.Precausality.mem_Iminus_singleton.2 hpq
  rw [hS.Iminus_eq_empty q hq0] at h2
  exact h2

/-- **An instance of the hypotheses of the three rows at once**, for `α > 0`, `α ≠ 2π`: `𝔼_α ⊔ 𝔼_0`, globally hyperbolic and strongly causal, with
massive points of type `α` and BTZ points. A causal curve leaves the BTZ line, another crosses the particle and its regular points are
not connected, and `x ↦ I⁻(x)` is not injective on the whole manifold. -/
theorem exists_instance {α : ℝ} (h0 : 0 < α) (h2 : α ≠ 2 * π) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : SingularGXStructure 𝐆 𝐗 N) (D : Causal.Causality N),
      IsSpacetime D ∧ D.GloballyHyperbolic ∧ D.StronglyCausal ∧ (singType N α).Nonempty ∧ (singType N 0).Nonempty ∧
      (∃ (I : Set ℝ) (c : ℝ → N), D.CausalCurveIn ⊤ I c ∧ (c '' I ∩ singType N 0).Nonempty ∧ (c '' I ∩ regType N {β | 0 < β}).Nonempty) ∧
      (∃ (I : Set ℝ) (c : ℝ → N), D.CausalCurveIn ⊤ I c ∧ ¬ IsPreconnected (c '' I ∩ Reg 𝐆 𝐗 N)) ∧
      ¬ Injective (fun x : N => D.Iminus ⊤ {x}) := by
  obtain ⟨_, N, _, tN, _, sN, _, D, _, -, hD, hφ, -, -, hα, hz, -⟩ := EGeZeroBridge.exists_instance h0 h2
  have hG := hφ.globallyHyperbolic_target
  obtain ⟨p, hp⟩ := hα
  obtain ⟨q, hq⟩ := hz
  haveI := hD.t2
  refine ⟨N, tN, sN, D, hD, hG, hG.stronglyCausal (singularFlatAxioms hD).tarentin, ⟨p, hp⟩, ⟨q, hq⟩, exists_curve_leaving hD hq, ?_, fun hi => ?_⟩
  · obtain ⟨I, c, hc, -, h⟩ := exists_curve_reg_disconnected hD hG h0 hp
    exact ⟨I, c, hc, h⟩
  · obtain ⟨r, -, hr, h⟩ := exists_Iminus_eq hD hq
    exact hr (hi h)

end EGeZeroCausality
end GX
