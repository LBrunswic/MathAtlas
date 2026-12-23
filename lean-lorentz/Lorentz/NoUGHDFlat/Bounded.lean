import Lorentz.GloballyHyperbolic

/-!
# Global hyperbolicity above a globally hyperbolic base

Programme target T-loc-quasilinear-no-ughd-flat (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.** A tool for
`Lorentz.NoUGHDFlat.Product`; no statement of a paper, no metric: two causalities (`Causal.Causality`).

`C` is a causality on `N`, `D` one on `M`, `π : N → M` and `f : N → F`, `F` a normed space where bounded closed sets are compact. `HasBoundedFibres C D π f`: `(π, f)` embeds `N` in
`M × F` as a closed subset, `π` maps `≤` to `≤`, and near each point of `M` there is a function `φ` with `‖f y - f x‖ ≤ φ (π y) - φ (π x)` for `x ≤ y`. For the product of a
Lorentzian manifold with `F` that bound says that a causal curve goes no farther in `F` than its length in `M`.

* `HasBoundedFibres.globallyHyperbolic`: if `D` is globally hyperbolic and tarentin, `M` Hausdorff and second countable, `C` causally arc-connected and `≤` locally closed in `N`,
  then `C` is globally hyperbolic. No limit curve is used: a relation `x ≤ y` in a
  compact set is a chain of boundedly many short ones, and a limit of short ones is one by the local hypothesis.
* `HasBoundedFibres.isCauchySurface`: if moreover `S` is a Cauchy surface of `M`, `D` is causally arc-connected, `C` is tarentin and no point of `N` is its own causal future or its own
  causal past, then `π⁻¹(S)` is one of `N`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter

noncomputable section

namespace Lorentz

universe u v w

/-- On a compact set of pairs on which `T` increases strictly outside an open set `O`, the pairs along which `T` increases little are in `O`. -/
theorem exists_forall_mem_of_sub_lt {X : Type*} [TopologicalSpace X] {R O : Set (X × X)} (hR : IsCompact R) (hO : IsOpen O) {T : X → ℝ}
    (hT : Continuous T) (h : ∀ p ∈ R, p ∉ O → T p.1 < T p.2) : ∃ δ > 0, ∀ p ∈ R, T p.2 - T p.1 < δ → p ∈ O := by
  have hK : IsCompact (R \ O) := hR.diff hO
  have hc : Continuous fun p : X × X ↦ T p.2 - T p.1 := by fun_prop
  rcases (R \ O).eq_empty_or_nonempty with h0 | h0
  · exact ⟨1, one_pos, fun p hp _ ↦ by_contra fun hpO ↦ (h0 ▸ (⟨hp, hpO⟩ : p ∈ R \ O) : p ∈ (∅ : Set (X × X)))⟩
  · obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn h0 hc.continuousOn
    exact ⟨T q.2 - T q.1, sub_pos.2 (h q hq.1 hq.2), fun p hp hlt ↦ by_contra fun hpO ↦ absurd (hmin ⟨hp, hpO⟩) (not_le.2 hlt)⟩

variable {N : Type u} [TopologicalSpace N] {M : Type v} [TopologicalSpace M]

/-- A relation whose diamond is in the open set `O` is a relation of `O`. -/
theorem causality_le_of_forall_mem {C : Causal.Causality N} (hC : C.CausallyArcConnected) {O : Opens N} {x y : N} (hxy : C.le ⊤ x y)
    (h : ∀ z, C.le ⊤ x z → C.le ⊤ z y → z ∈ O) : C.le O x y := by
  obtain ⟨c, hc, rfl, rfl⟩ := ((hC ⊤ le_rfl x y).1).1 hxy
  exact ((hC O le_top _ _).1).2 ⟨c, hc.restrict le_rfl le_rfl le_top fun t ht ↦
    h _ (hc.le_of_le le_rfl ht.1 ht.2) (hc.le_of_le ht.1 ht.2 le_rfl), rfl, rfl⟩

/-- Along `x ≤ y` a continuous function takes the values between. -/
theorem exists_le_le_eq {C : Causal.Causality N} (hC : C.CausallyArcConnected) {T : N → ℝ} (hT : Continuous T) {x y : N} (hxy : C.le ⊤ x y) {r : ℝ}
    (h1 : T x ≤ r) (h2 : r ≤ T y) : ∃ z, C.le ⊤ x z ∧ C.le ⊤ z y ∧ T z = r := by
  obtain ⟨c, hc, rfl, rfl⟩ := ((hC ⊤ le_rfl x y).1).1 hxy
  have hcc : ContinuousOn (fun t ↦ T (c t)) (Icc 0 1) := hT.comp_continuousOn (Causal.CurveOn.continuousOn C.isRelFamily_le hc)
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one hcc ⟨h1, h2⟩
  exact ⟨c t, hc.le_of_le le_rfl ht.1 ht.2, hc.le_of_le ht.1 ht.2 le_rfl, e⟩

variable {F : Type w} [NormedAddCommGroup F]

/-- **`N` over `M` with bounded fibres**: see the module docstring. -/
structure HasBoundedFibres (C : Causal.Causality N) (D : Causal.Causality M) (π : C(N, M)) (f : N → F) : Prop where
  isClosedEmbedding : IsClosedEmbedding fun x ↦ (π x, f x)
  map_le : ∀ (U : Opens M) (x y : N), C.le (Opens.comap π U) x y → D.le U (π x) (π y)
  bound : ∀ m : M, ∃ U : Opens M, m ∈ U ∧ ∃ φ : M → ℝ, ContinuousAt φ m ∧
    ∀ x y : N, C.le (Opens.comap π U) x y → ‖f y - f x‖ ≤ φ (π y) - φ (π x)

/-- `≤` is locally closed: every point has an open neighbourhood `V` such that `≤_V` is closed in `V × V`. -/
def IsLocallyClosedLE (C : Causal.Causality N) : Prop :=
  ∀ x : N, ∃ V : Opens N, x ∈ V ∧ ∀ a ∈ V, ∀ b ∈ V, (a, b) ∈ closure {p : N × N | C.le V p.1 p.2} → C.le V a b

namespace HasBoundedFibres

variable {C : Causal.Causality N} {D : Causal.Causality M} {π : C(N, M)} {f : N → F} (h : HasBoundedFibres C D π f)
include h

theorem continuous_snd : Continuous f := _root_.continuous_snd.comp h.isClosedEmbedding.continuous

theorem map_le_top {x y : N} (hxy : C.le ⊤ x y) : D.le ⊤ (π x) (π y) := h.map_le ⊤ x y hxy

theorem ext {x y : N} (h1 : π x = π y) (h2 : f x = f y) : x = y := h.isClosedEmbedding.injective (Prod.ext h1 h2)

/-- Above a compact set, bounded in `F`: compact. -/
theorem isCompact_preimage [ProperSpace F] {K : Set M} (hK : IsCompact K) (a : F) (B : ℝ) : IsCompact {x : N | π x ∈ K ∧ ‖f x - a‖ ≤ B} := by
  have h1 := h.isClosedEmbedding.isCompact_preimage (hK.prod (isCompact_closedBall a B))
  convert h1 using 1
  ext x
  exact and_congr Iff.rfl mem_closedBall_iff_norm.symm

variable (hC : C.CausallyArcConnected)
include hC

/-- **Short relations are short in `F`.** -/
theorem exists_nhds_norm_le (hSC : D.StronglyCausal) (m : M) {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ 𝓝 m, ∀ x y, C.le ⊤ x y → π x ∈ V → π y ∈ V → ‖f y - f x‖ ≤ ε := by
  obtain ⟨U, hmU, φ, hφ, hb⟩ := h.bound m
  have h1 : ∀ᶠ z in 𝓝 m, z ∈ U ∧ |φ z - φ m| < ε / 2 :=
    Filter.Eventually.and (U.isOpen.mem_nhds hmU) (by simpa [Real.dist_eq] using Metric.tendsto_nhds.1 hφ (ε / 2) (by linarith))
  obtain ⟨V, hV, hVW, hconv⟩ := hSC m _ h1
  refine ⟨V, hV, fun x y hxy hx hy ↦ ?_⟩
  have h2 : C.le (Opens.comap π U) x y := causality_le_of_forall_mem hC hxy fun z hz1 hz2 ↦
    (hVW (hconv.2 _ hx _ hy (Causal.Causality.mem_diamond.2 ⟨h.map_le_top hz1, h.map_le_top hz2⟩))).1
  have h3 := abs_lt.1 (hVW hx).2
  have h4 := abs_lt.1 (hVW hy).2
  linarith [hb x y h2]

section Strong

variable (hSC : D.StronglyCausal)
include hSC

theorem eq_of_le_of_eq {x y : N} (hxy : C.le ⊤ x y) (e : π x = π y) : x = y := by
  refine h.ext e ?_
  refine (sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε ↦ ?_))).symm
  obtain ⟨V, hV, hb⟩ := h.exists_nhds_norm_le hC hSC (π x) hε
  rw [zero_add]
  exact hb x y hxy (mem_of_mem_nhds hV) (e ▸ mem_of_mem_nhds hV)

/-- **A limit of relations between two points with one projection is an equality.** -/
theorem eq_of_mem_closure {a b : N} (hab : (a, b) ∈ closure {p : N × N | C.le ⊤ p.1 p.2}) (e : π a = π b) : a = b := by
  refine h.ext e ?_
  refine (sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε ↦ ?_))).symm
  obtain ⟨V, hV, hb⟩ := h.exists_nhds_norm_le hC hSC (π a) hε
  have hfc := h.continuous_snd
  have h1 : IsOpen {p : N × N | π p.1 ∈ interior V ∧ π p.2 ∈ interior V} :=
    (isOpen_interior.preimage (by fun_prop : Continuous fun p : N × N ↦ π p.1)).inter
      (isOpen_interior.preimage (by fun_prop : Continuous fun p : N × N ↦ π p.2))
  have h2 : IsClosed {p : N × N | ‖f p.2 - f p.1‖ ≤ ε} := isClosed_le (by fun_prop) continuous_const
  rw [zero_add]
  have h3 := h1.inter_closure (t := {p : N × N | C.le ⊤ p.1 p.2}) ⟨⟨mem_interior_iff_mem_nhds.2 hV, e ▸ mem_interior_iff_mem_nhds.2 hV⟩, hab⟩
  exact closure_minimal (fun p hp ↦ hb _ _ hp.2 (interior_subset hp.1.1) (interior_subset hp.1.2)) h2 h3

/-- Diamonds with ends near `x` are near `x`. -/
theorem exists_nhds_diamond_subset (x : N) {O : Set N} (hO : O ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, ∀ a ∈ W, ∀ b ∈ W, ∀ z, C.le ⊤ a z → C.le ⊤ z b → z ∈ O := by
  rw [h.isClosedEmbedding.isInducing.nhds_eq_comap, mem_comap] at hO
  obtain ⟨O', hO', hsub⟩ := hO
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hO'
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1 hB
  obtain ⟨V, hV, hb⟩ := h.exists_nhds_norm_le hC hSC (π x) (ε := r / 3) (by linarith)
  obtain ⟨V', hV', hVV, hconv⟩ := hSC (π x) _ (inter_mem hV hA)
  have hfc := h.continuous_snd
  refine ⟨π ⁻¹' V' ∩ f ⁻¹' Metric.ball (f x) (r / 3), inter_mem (π.continuous.continuousAt.preimage_mem_nhds hV')
    (hfc.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (by linarith))), fun a ha b hb' z h1 h2 ↦ hsub (hAB ⟨?_, hrB ?_⟩)⟩
  · exact (hVV (hconv.2 _ ha.1 _ hb'.1 (Causal.Causality.mem_diamond.2 ⟨h.map_le_top h1, h.map_le_top h2⟩))).2
  · have hz := hVV (hconv.2 _ ha.1 _ hb'.1 (Causal.Causality.mem_diamond.2 ⟨h.map_le_top h1, h.map_le_top h2⟩))
    have h3 := hb a z h1 (hVV ha.1).1 hz.1
    have h4 : ‖f a - f x‖ < r / 3 := mem_ball_iff_norm.1 ha.2
    rw [mem_ball_iff_norm]
    calc ‖f z - f x‖ = ‖(f z - f a) + (f a - f x)‖ := by congr 1; abel
      _ ≤ ‖f z - f a‖ + ‖f a - f x‖ := norm_add_le _ _
      _ < r := by linarith

/-- `C` is causal when `D` is. -/
theorem isCausal (hcaus : D.IsCausal) : C.IsCausal := fun _ _ h1 h2 ↦
  h.eq_of_le_of_eq hC hSC h1 (hcaus (h.map_le_top h1) (h.map_le_top h2))

end Strong

/-! ### A bound above a compact set -/

section Time

variable {t : M → ℝ} (htc : Continuous t) (hts : ∀ x y, D.le ⊤ x y → x ≠ y → t x < t y)
include htc hts

/-- **Above a compact set, relations are bounded in `F`.** -/
theorem exists_norm_le [T2Space M] (hSC : D.StronglyCausal) (hcl : IsClosed {z : M × M | D.le ⊤ z.1 z.2}) {K : Set M} (hK : IsCompact K) :
    ∃ B : ℝ, ∀ x y, C.le ⊤ x y → (∀ z, C.le ⊤ x z → C.le ⊤ z y → π z ∈ K) → ‖f y - f x‖ ≤ B := by
  choose V hV hb using fun m ↦ h.exists_nhds_norm_le hC hSC m one_pos
  set O : Set (M × M) := ⋃ m, interior (V m) ×ˢ interior (V m)
  have hO : IsOpen O := isOpen_iUnion fun m ↦ isOpen_interior.prod isOpen_interior
  obtain ⟨δ, hδ, hδ'⟩ := exists_forall_mem_of_sub_lt ((hK.prod hK).inter_right hcl) hO htc fun p hp hpO ↦ hts _ _ hp.2 fun e ↦ hpO
    (mem_iUnion.2 ⟨p.1, mem_interior_iff_mem_nhds.2 (hV _), e ▸ mem_interior_iff_mem_nhds.2 (hV _)⟩)
  have hTc : Continuous fun x ↦ t (π x) := htc.comp π.continuous
  have key : ∀ n : ℕ, ∀ x y, C.le ⊤ x y → (∀ z, C.le ⊤ x z → C.le ⊤ z y → π z ∈ K) → t (π y) - t (π x) ≤ n * (δ / 2) → ‖f y - f x‖ ≤ n := by
    intro n
    induction n with
    | zero =>
      intro x y hxy _ hle
      have e : π x = π y := by_contra fun hne ↦ by
        have := hts _ _ (h.map_le_top hxy) hne
        simp at hle; linarith
      rw [h.eq_of_le_of_eq hC hSC hxy e]; simp
    | succ n ih =>
      intro x y hxy hz hle
      have hxx := C.le_refl (U := ⊤) (x := x) trivial
      have hyy := C.le_refl (U := ⊤) (x := y) trivial
      rcases le_total (t (π y) - t (π x)) (n * (δ / 2)) with h1 | h1
      · exact (ih x y hxy hz h1).trans (by push_cast; linarith)
      · have hn : (0 : ℝ) ≤ n * (δ / 2) := by positivity
        obtain ⟨z, hxz, hzy, e⟩ := exists_le_le_eq hC hTc hxy (r := t (π x) + n * (δ / 2)) (by linarith) (by linarith)
        have e : t (π z) = t (π x) + n * (δ / 2) := e
        have h2 := ih x z hxz (fun w h3 h4 ↦ hz w h3 (C.le_trans h4 hzy)) (by linarith)
        have h3 : (π z, π y) ∈ O := hδ' (π z, π y) ⟨⟨hz z hxz hzy, hz y hxy hyy⟩, h.map_le_top hzy⟩ (by
          push_cast at hle; change t (π y) - t (π z) < δ; linarith)
        obtain ⟨m, h4, h5⟩ := mem_iUnion.1 h3
        have h6 := hb m z y hzy (interior_subset h4) (interior_subset h5)
        have h7 : ‖f y - f x‖ ≤ ‖f y - f z‖ + ‖f z - f x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        push_cast
        linarith
  obtain ⟨a, ha⟩ := (hK.image htc).bddBelow
  obtain ⟨b, hb'⟩ := (hK.image htc).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_ge ((b - a) / (δ / 2))
  refine ⟨n, fun x y hxy hz ↦ key n x y hxy hz ?_⟩
  have h1 := ha (mem_image_of_mem t (hz x (C.le_refl trivial) hxy))
  have h2 := hb' (mem_image_of_mem t (hz y hxy (C.le_refl trivial)))
  have h3 := (div_le_iff₀ (by linarith)).1 hn
  linarith

/-! ### Limits of relations -/

/-- **A limit of relations whose diamonds are in a compact set is a relation.** -/
theorem le_of_mem_closure [T2Space M] (hSC : D.StronglyCausal) (hcl : IsClosed {z : M × M | D.le ⊤ z.1 z.2}) (hloc : IsLocallyClosedLE C)
    {K : Set N} (hK : IsCompact K) {a b : N}
    (hab : (a, b) ∈ closure {p : N × N | C.le ⊤ p.1 p.2 ∧ ∀ z, C.le ⊤ p.1 z → C.le ⊤ z p.2 → z ∈ K}) : C.le ⊤ a b := by
  haveI : T2Space N := .of_injective_continuous h.isClosedEmbedding.injective h.isClosedEmbedding.continuous
  have hTc : Continuous fun x ↦ t (π x) := htc.comp π.continuous
  set L : Set (N × N) := {p | C.le ⊤ p.1 p.2} with hL
  have hproj : ∀ p ∈ closure L, D.le ⊤ (π p.1) (π p.2) := fun p hp ↦
    closure_minimal (t := {p : N × N | D.le ⊤ (π p.1) (π p.2)}) (fun p hp ↦ h.map_le_top hp)
      (hcl.preimage (by fun_prop : Continuous fun p : N × N ↦ (π p.1, π p.2))) hp
  -- small open sets on which `≤` is closed
  have hW : ∀ x : N, ∃ W : Set N, IsOpen W ∧ x ∈ W ∧ ∀ a ∈ W, ∀ b ∈ W, (a, b) ∈ closure L → C.le ⊤ a b := fun x ↦ by
    obtain ⟨V, hxV, hVc⟩ := hloc x
    obtain ⟨W, hW, hWV⟩ := h.exists_nhds_diamond_subset hC hSC x (inter_mem (V.isOpen.mem_nhds hxV) univ_mem)
    refine ⟨interior W, isOpen_interior, mem_interior_iff_mem_nhds.2 hW, fun a ha b hb hab ↦ ?_⟩
    have ha' := interior_subset ha
    have hb' := interior_subset hb
    have h1 : ∀ p ∈ W ×ˢ W, C.le ⊤ p.1 p.2 → C.le V p.1 p.2 := fun p hp hle ↦
      causality_le_of_forall_mem hC hle fun z h1 h2 ↦ (hWV _ hp.1 _ hp.2 z h1 h2).1
    have h2 := (isOpen_interior.prod isOpen_interior : IsOpen (interior W ×ˢ interior W)).inter_closure (t := L) ⟨⟨ha, hb⟩, hab⟩
    have h3 : (a, b) ∈ closure {p : N × N | C.le V p.1 p.2} :=
      closure_mono (fun p hp ↦ h1 p ⟨interior_subset hp.1.1, interior_subset hp.1.2⟩ hp.2) h2
    have hcV : ∀ c ∈ interior W, c ∈ V := fun c hc ↦
      (hWV c (interior_subset hc) c (interior_subset hc) c (C.le_refl trivial) (C.le_refl trivial)).1
    exact C.le_mono le_top (hVc a (hcV a ha) b (hcV b hb) h3)
  choose W hWo hxW hWc using hW
  set O : Set (N × N) := ⋃ x, W x ×ˢ W x
  have hO : IsOpen O := isOpen_iUnion fun x ↦ (hWo x).prod (hWo x)
  obtain ⟨δ, hδ, hδ'⟩ := exists_forall_mem_of_sub_lt ((hK.prod hK).inter_right isClosed_closure (s := K ×ˢ K) (t := closure L)) hO hTc
    fun p hp hpO ↦ by
      refine hts _ _ (hproj p hp.2) fun e ↦ hpO (mem_iUnion.2 ⟨p.1, hxW _, ?_⟩)
      rw [← h.eq_of_mem_closure hC hSC (a := p.1) (b := p.2) hp.2 e]; exact hxW _
  set E : ℕ → Set (N × N) := fun n ↦ {p | (C.le ⊤ p.1 p.2 ∧ ∀ z, C.le ⊤ p.1 z → C.le ⊤ z p.2 → z ∈ K) ∧ t (π p.2) - t (π p.1) ≤ n * (δ / 2)}
  have hEL : ∀ n, E n ⊆ L := fun n p hp ↦ hp.1.1
  have key : ∀ n : ℕ, ∀ a b, (a, b) ∈ closure (E n) → C.le ⊤ a b := by
    intro n
    induction n with
    | zero =>
      intro a b hab
      have h1 : t (π b) - t (π a) ≤ 0 := closure_minimal (t := {p : N × N | t (π p.2) - t (π p.1) ≤ 0})
        (fun p hp ↦ by simpa using hp.2) (isClosed_le (by fun_prop) continuous_const) hab
      have h2 := closure_mono (hEL 0) hab
      have e : π a = π b := by_contra fun hne ↦ by linarith [hts _ _ (hproj _ h2) hne]
      rw [h.eq_of_mem_closure hC hSC h2 e]
      exact C.le_refl trivial
    | succ n ih =>
      intro a b hab
      obtain ⟨u, hu, hle⟩ := mem_closure_iff_ultrafilter.1 hab
      -- the intermediate points
      have hmid : ∀ p : N × N, ∃ c : N, p ∈ E (n + 1) → c ∈ K ∧ (p.1, c) ∈ E n ∧ C.le ⊤ c p.2 ∧ t (π p.2) - t (π c) ≤ δ / 2 := fun p ↦ by
        by_cases hp : p ∈ E (n + 1)
        · obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp
          have hn : (0 : ℝ) ≤ n * (δ / 2) := by positivity
          push_cast at hp3
          have hxx := C.le_refl (U := ⊤) (x := p.1) trivial
          have hyy := C.le_refl (U := ⊤) (x := p.2) trivial
          rcases le_total (t (π p.2) - t (π p.1)) (n * (δ / 2)) with h1 | h1
          · exact ⟨p.2, fun _ ↦ ⟨hp2 _ hp1 hyy, ⟨⟨hp1, hp2⟩, h1⟩, hyy, by linarith⟩⟩
          · obtain ⟨z, hxz, hzy, e⟩ := exists_le_le_eq hC hTc hp1 (r := t (π p.1) + n * (δ / 2)) (by linarith) (by linarith)
            have e : t (π z) = t (π p.1) + n * (δ / 2) := e
            exact ⟨z, fun _ ↦ ⟨hp2 z hxz hzy, ⟨⟨hxz, fun w h3 h4 ↦ hp2 w h3 (C.le_trans h4 hzy)⟩, by change t (π z) - t (π p.1) ≤ _; linarith⟩, hzy,
              by linarith⟩⟩
        · exact ⟨p.1, fun h ↦ absurd h hp⟩
      choose c hc using hmid
      have hcK : ∀ᶠ p in (u : Filter (N × N)), c p ∈ K := by filter_upwards [hu] with p hp using (hc p hp).1
      obtain ⟨c₀, hc₀K, hc₀⟩ := hK.ultrafilter_le_nhds' (u.map c) hcK
      have hc₀ : Tendsto c u (𝓝 c₀) := hc₀
      have h1 : Tendsto (fun p : N × N ↦ p.1) u (𝓝 a) := (continuous_fst.tendsto (a, b)).comp hle
      have h2 : Tendsto (fun p : N × N ↦ p.2) u (𝓝 b) := (_root_.continuous_snd.tendsto (a, b)).comp hle
      have h3 : C.le ⊤ a c₀ := ih a c₀ (mem_closure_of_tendsto (h1.prodMk_nhds hc₀) (by filter_upwards [hu] with p hp using (hc p hp).2.1))
      have h4 : (c₀, b) ∈ closure L := mem_closure_of_tendsto (hc₀.prodMk_nhds h2) (by filter_upwards [hu] with p hp using (hc p hp).2.2.1)
      have hbK : b ∈ K := hK.isClosed.mem_of_tendsto h2 (by
        filter_upwards [hu] with p hp using hp.1.2 _ hp.1.1 (C.le_refl trivial))
      have h5 : t (π b) - t (π c₀) ≤ δ / 2 :=
        le_of_tendsto (((hTc.tendsto b).comp h2).sub ((hTc.tendsto c₀).comp hc₀)) (by filter_upwards [hu] with p hp using (hc p hp).2.2.2)
      obtain ⟨x, hx1, hx2⟩ := mem_iUnion.1 (hδ' (c₀, b) ⟨⟨hc₀K, hbK⟩, h4⟩ (by change t (π b) - t (π c₀) < δ; linarith))
      exact C.le_trans h3 (hWc x c₀ hx1 b hx2 h4)
  obtain ⟨A, hA⟩ := (hK.image hTc).bddBelow
  obtain ⟨B, hB⟩ := (hK.image hTc).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_ge ((B - A) / (δ / 2))
  have hsub : {p : N × N | C.le ⊤ p.1 p.2 ∧ ∀ z, C.le ⊤ p.1 z → C.le ⊤ z p.2 → z ∈ K} ⊆ E n := by
    intro p hp
    refine ⟨hp, ?_⟩
    have h1 : A ≤ t (π p.1) := hA (mem_image_of_mem _ (hp.2 p.1 (C.le_refl trivial) hp.1))
    have h2 : t (π p.2) ≤ B := hB (mem_image_of_mem _ (hp.2 p.2 hp.1 (C.le_refl trivial)))
    have h3 := (div_le_iff₀ (by linarith)).1 hn
    linarith
  exact key n a b (closure_mono hsub hab)

end Time

/-! ### The two theorems -/

section Main

variable [ProperSpace F] [T2Space M] [SecondCountableTopology M] (hT : D.Tarentin) (hG : D.GloballyHyperbolic) (hloc : IsLocallyClosedLE C)
include hT hG

/-- Above a diamond of `M`, `J⁺(p)` is in a compact set. -/
theorem exists_isCompact (p : N) (q : M) :
    ∃ K : Set N, IsCompact K ∧ ∀ z, C.le ⊤ p z → D.le ⊤ (π z) q → z ∈ K := by
  obtain ⟨t, htc, hts⟩ := hG.hasTimeFunction hT
  obtain ⟨B, hB⟩ := h.exists_norm_le hC htc hts (hG.stronglyCausal hT) (hG.isClosed_le hT) (hG.2 (π p) q)
  exact ⟨_, h.isCompact_preimage (hG.2 (π p) q) (f p) B, fun z h1 h2 ↦ ⟨Causal.Causality.mem_diamond.2 ⟨h.map_le_top h1, h2⟩,
    hB p z h1 fun w h3 h4 ↦ Causal.Causality.mem_diamond.2 ⟨h.map_le_top h3, D.le_trans (h.map_le_top h4) h2⟩⟩⟩

/-- The same for `J⁻(p)`. -/
theorem exists_isCompact_past (p : N) (q : M) :
    ∃ K : Set N, IsCompact K ∧ ∀ z, C.le ⊤ z p → D.le ⊤ q (π z) → z ∈ K := by
  obtain ⟨t, htc, hts⟩ := hG.hasTimeFunction hT
  obtain ⟨B, hB⟩ := h.exists_norm_le hC htc hts (hG.stronglyCausal hT) (hG.isClosed_le hT) (hG.2 q (π p))
  exact ⟨_, h.isCompact_preimage (hG.2 q (π p)) (f p) B, fun z h1 h2 ↦ ⟨Causal.Causality.mem_diamond.2 ⟨h2, h.map_le_top h1⟩, by
    rw [norm_sub_rev]
    exact hB z p h1 fun w h3 h4 ↦ Causal.Causality.mem_diamond.2 ⟨D.le_trans h2 (h.map_le_top h3), h.map_le_top h4⟩⟩⟩

include hloc

/-- **`N` is globally hyperbolic.** -/
theorem globallyHyperbolic : C.GloballyHyperbolic := by
  have hSC := hG.stronglyCausal hT
  refine ⟨h.isCausal hC hSC hG.1, fun p q ↦ ?_⟩
  obtain ⟨t, htc, hts⟩ := hG.hasTimeFunction hT
  obtain ⟨K, hK, hK'⟩ := h.exists_isCompact hC hT hG p (π q)
  haveI : T2Space N := .of_injective_continuous h.isClosedEmbedding.injective h.isClosedEmbedding.continuous
  have hsub : C.diamond ⊤ p q ⊆ K := fun z hz ↦ by
    obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hz
    exact hK' z h1 (h.map_le_top h2)
  refine hK.of_isClosed_subset (isClosed_of_closure_subset fun z hz ↦ ?_) hsub
  have key := fun a b ↦ h.le_of_mem_closure (a := a) (b := b) hC htc hts hSC (hG.isClosed_le hT) hloc hK
  refine Causal.Causality.mem_diamond.2 ⟨key p z ?_, key z q ?_⟩
  · refine map_mem_closure (f := fun z ↦ (p, z)) (by fun_prop) hz fun w hw ↦ ?_
    obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hw
    exact ⟨h1, fun x h3 h4 ↦ hsub (Causal.Causality.mem_diamond.2 ⟨h3, C.le_trans h4 h2⟩)⟩
  · refine map_mem_closure (f := fun z ↦ (z, q)) (by fun_prop) hz fun w hw ↦ ?_
    obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hw
    exact ⟨h2, fun x h3 h4 ↦ hsub (Causal.Causality.mem_diamond.2 ⟨C.le_trans h1 h3, h4⟩)⟩

omit hC hT hG hloc [ProperSpace F] [T2Space M] [SecondCountableTopology M] in
/-- `π` maps a causal curve to a causal curve. -/
theorem causalCurveIn_comp {I : Set ℝ} {c : ℝ → N} (hc : C.CausalCurveIn ⊤ I c) : D.CausalCurveIn ⊤ I fun s ↦ π (c s) :=
  ⟨hc.nonempty, hc.ordConnected, fun a ha b hb ↦ ⟨fun _ _ ↦ trivial, fun s hs U _ hsU ↦ by
    obtain ⟨l, r, hl, hr, H⟩ := (hc.curve a ha b hb).rel s hs (Opens.comap π U) le_top hsU
    exact ⟨l, r, hl, hr, fun x hx y hy h1 h2 h3 ↦ h.map_le U _ _ (H x hx y hy h1 h2 h3)⟩⟩⟩

/-- **The preimage of a Cauchy surface of `M` is a Cauchy surface of `N`**, when no point of `N` is its own causal future or its own causal past. -/
theorem isCauchySurface (hD : D.CausallyArcConnected) (hJp : ∀ x, C.Jplus ⊤ {x} ≠ {x}) (hJm : ∀ x, C.Jminus ⊤ {x} ≠ {x})
    (hCT : C.Tarentin) {S : Set M} (hS : D.IsCauchySurface S) : C.IsCauchySurface (π ⁻¹' S) := by
  haveI : T2Space N := .of_injective_continuous h.isClosedEmbedding.injective h.isClosedEmbedding.continuous
  have hGN := h.globallyHyperbolic hC hT hG hloc
  have hSC := hG.stronglyCausal hT
  have hac := hS.isAcausal_of_t1_secondCountable hD
  intro I c hc
  obtain ⟨ψ, -, -, hψ, hd⟩ := hc.reparam hC hGN.1 hJm hJp
  have hm : ∀ s, ψ s ∈ I := fun s ↦ hψ ▸ mem_range_self s
  set d := c ∘ ψ with hddef
  have hmono : ∀ s s', s ≤ s' → C.le ⊤ (d s) (d s') := fun s s' hss ↦ hd.1.le_of_le trivial trivial hss
  have hdc : Continuous d := hd.1.continuous
  -- the curve meets `S`
  have hmeet : ∃ s, π (d s) ∈ S := by
    obtain ⟨J, γ, hγ, hsub⟩ := Causal.Causality.exists_inextensible_of_t1_secondCountable (h.causalCurveIn_comp hd.1)
    obtain ⟨q, ⟨⟨r, hr, rfl⟩, hqS⟩, -⟩ := hS J γ hγ
    have hcmp : ∀ s, D.le ⊤ (π (d s)) (γ r) ∨ D.le ⊤ (γ r) (π (d s)) := fun s ↦ by
      obtain ⟨r', hr', e⟩ := hsub ⟨s, trivial, rfl⟩
      have e : γ r' = π (d s) := e
      rw [← e]
      exact (le_total r' r).imp (hγ.1.le_of_le hr' hr) (hγ.1.le_of_le hr hr')
    have hcl := hG.isClosed_le hT
    by_cases h1 : ∀ s, D.le ⊤ (π (d s)) (γ r)
    · -- the curve stays in a compact set to the future
      exfalso
      obtain ⟨K, hK, hK'⟩ := h.exists_isCompact hC hT hG (d 0) (γ r)
      obtain ⟨p, -, hp⟩ := hK.exists_clusterPt (f := map d atTop) (by
        rw [le_principal_iff, mem_map]
        filter_upwards [eventually_ge_atTop 0] with s hs using hK' _ (hmono 0 s hs) (h1 s))
      refine hd.2 (Causal.Causality.futureExtensible_of_forall_ge hCT hGN hC hJp hd.1 (q := p) fun s ↦ ?_).extensible
      have h2 := isClosed_iff_clusterPt.1 (hGN.isClosed_Jplus_singleton hCT (d s)) p (hp.mono (by
        rw [le_principal_iff, mem_map]
        filter_upwards [eventually_ge_atTop s] with s' hs' using Causal.Precausality.mem_Jplus_singleton.2 (hmono s s' hs')))
      exact Causal.Precausality.mem_Jplus_singleton.1 h2
    by_cases h2 : ∀ s, D.le ⊤ (γ r) (π (d s))
    · exfalso
      obtain ⟨K, hK, hK'⟩ := h.exists_isCompact_past hC hT hG (d 0) (γ r)
      obtain ⟨p, -, hp⟩ := hK.exists_clusterPt (f := map d atBot) (by
        rw [le_principal_iff, mem_map]
        filter_upwards [eventually_le_atBot 0] with s hs using hK' _ (hmono s 0 hs) (h2 s))
      refine hd.2 (Causal.Causality.pastExtensible_of_forall_le hCT hGN hC hJm hd.1 (q := p) fun s ↦ ?_).extensible
      have h3 := isClosed_iff_clusterPt.1 (hGN.isClosed_Jminus_singleton hCT (d s)) p (hp.mono (by
        rw [le_principal_iff, mem_map]
        filter_upwards [eventually_le_atBot s] with s' hs' using Causal.Precausality.mem_Jminus_singleton.2 (hmono s' s hs')))
      exact Causal.Precausality.mem_Jminus_singleton.1 h3
    · -- `ℝ` is connected
      push Not at h1 h2
      obtain ⟨s₁, h1⟩ := h1
      obtain ⟨s₂, h2⟩ := h2
      have hπd : Continuous fun s ↦ π (d s) := π.continuous.comp hdc
      have hA : IsClosed {s | D.le ⊤ (π (d s)) (γ r)} := hcl.preimage (by fun_prop : Continuous fun s ↦ (π (d s), γ r))
      have hB : IsClosed {s | D.le ⊤ (γ r) (π (d s))} := hcl.preimage (by fun_prop : Continuous fun s ↦ (γ r, π (d s)))
      obtain ⟨s, -, hsA, hsB⟩ := isPreconnected_closed_iff.1 (isPreconnected_univ (α := ℝ)) _ _ hA hB (fun s _ ↦ hcmp s)
        ⟨s₂, trivial, (hcmp s₂).resolve_right h2⟩ ⟨s₁, trivial, (hcmp s₁).resolve_left h1⟩
      exact ⟨s, by rw [hG.1 hsA hsB]; exact hqS⟩
  obtain ⟨s, hs⟩ := hmeet
  refine ⟨d s, ⟨⟨ψ s, hm s, rfl⟩, hs⟩, ?_⟩
  rintro _ ⟨⟨r, hr, rfl⟩, hrS⟩
  have hrS : π (c r) ∈ S := hrS
  rcases le_total r (ψ s) with hle | hle
  · have h1 := hc.1.le_of_le hr (hm s) hle
    exact h.eq_of_le_of_eq hC hSC h1 (hac _ hrS _ hs (h.map_le_top h1))
  · have h1 := hc.1.le_of_le (hm s) hr hle
    exact (h.eq_of_le_of_eq hC hSC h1 (hac _ hs _ hrS (h.map_le_top h1))).symm

end Main

end HasBoundedFibres

end Lorentz
