import Causal.CauchySliceCausal
import Causal.OpenSetDictionary
import Causal.UnionGloballyHyperbolic
import Lorentz.QuasilinearFrontier.Abstract

/-!
# The part of a spacetime that depends on `S ∩ L` only

Programme target T-loc-quasilinear-slice (`programme/roadmap.toml`), the part without a metric. Source:
Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, Theorem 4.75 (`:1001–1022`), which
applies Theorem 4.64 in a component of an overlap. **No label is marked.**

In Theorem 4.75 the development `O` lies in a component `L` of `D_p ∩ D_q`; it contains `S ∩ L`, not `S`. The restart of
Theorem 4.64 is for `S ⊆ O`. Here the spacetime `U` is replaced by a smaller one, `W`, in which the Cauchy surface is `S ∩ L`.

* `Causality.exists_region`: `W`, the complement of `J⁺(S ∖ L) ∪ J⁻(S ∖ L)`, is open and causally convex, contains `O` and the
  boundary point `p` with (4.65), and `S ∩ W ⊆ O` is a Cauchy surface of it. `exists_regionOn`: the same in an open `U`.
* `Causality.IsCauchySurfaceOn.of_causallyConvexIn_of_related`: a Cauchy surface `S` of `B` is one of an open `V` causally convex in `B`
  if the points of `S` related to a point of `V` are in `V` (lean-causal has it for `S ⊆ V`).
* `Causality.isCauchySurfaceOn_iff_traceOpens`, `causallyConvexIn_imageOpens`: open subsets of an open subspace, read in the space.

## Hypothesis checklist

| paper | here |
|---|---|
| `U` globally hyperbolic with Cauchy surface `S` | ✓ carried, `S` in ETT's sense; arc-connected, push-up, chronal neighbours ⚠ named: true for a locally Lipschitz metric |
| `O ⊆ L`, `S ∩ L ⊆ O`, `S` a Cauchy surface of `O` | ✓ carried |
| `p ∈ ∂O ∩ L` with (4.65) | ✓ carried |

## SCOPE (disclosed)

* The paper goes another way (`:1014–1021`): in a component `A` it applies Theorem 4.64 to the domains of dependence of a component `S_A`
  of `S_p ∩ S_q ∩ A`, of which `S_A` is a Cauchy surface. Here no domain of dependence is used: the argument of Theorem 4.64 is run in `A`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter
open Causal.GluingGeneric (traceOpens)

namespace Causal

universe u

variable {M : Type u} [TopologicalSpace M]

namespace Causality

variable {C : Causality M} {S : Set M}

/-! ### Open subsets of an open subspace -/

/-- `S` is a Cauchy surface of `N ⊆ W` in `M` iff its trace is one of `N` in the space `W`. -/
theorem isCauchySurfaceOn_iff_traceOpens {W N : Opens M} (hN : N ≤ W) :
    C.IsCauchySurfaceOn N S ↔ ((C.restrict W).toSubtype).IsCauchySurfaceOn (traceOpens W N) (Subtype.val ⁻¹' S) := by
  have key := IsEMorphismOn.isCauchySurfaceOn_image_iff (isEMorphism_val_restrict C W)
    Subtype.val_injective.injOn (V := traceOpens W N) le_top (U := N)
    (by
      change (N : Set M) = Subtype.val '' (Subtype.val ⁻¹' (N : Set M))
      rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 hN])
    (S := Subtype.val ⁻¹' (S ∩ N)) (fun _ hx ↦ hx.2)
  rw [image_preimage_eq_inter_range, Subtype.range_coe] at key
  constructor
  · intro h
    refine (key.2 (h.of_inter_eq ?_)).of_inter_eq ?_
    · ext x; exact ⟨fun hx ↦ ⟨hx.1.1.1, hx.2⟩, fun hx ↦ ⟨⟨hx, hN hx.2⟩, hx.2⟩⟩
    · ext x; exact ⟨fun hx ↦ ⟨⟨hx.1, hx.2⟩, hx.2⟩, fun hx ↦ ⟨hx.1.1, hx.2⟩⟩
  · intro h
    refine (key.1 (h.of_inter_eq ?_)).of_inter_eq ?_
    · ext x; exact ⟨fun hx ↦ ⟨hx.1.1, hx.2⟩, fun hx ↦ ⟨⟨hx.1, hx.2⟩, hx.2⟩⟩
    · ext x; exact ⟨fun hx ↦ ⟨⟨hx, hN hx.2⟩, hx.2⟩, fun hx ↦ ⟨hx.1.1.1, hx.2⟩⟩

/-- An open set causally convex in the space `W` is causally convex in the open `W` of `M`. -/
theorem causallyConvexIn_imageOpens {W : Opens M} {N : Opens W}
    (h : ((C.restrict W).toSubtype).CausallyConvexIn (N : Set W) ⊤) : C.CausallyConvexIn (imageOpens N : Set M) W := by
  refine ⟨imageOpens_le N, ?_⟩
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ z hz
  have hzW : z ∈ W := C.le_mem_right (mem_diamond.1 hz).1
  refine ⟨⟨z, hzW⟩, h.2 p hp q hq ?_, rfl⟩
  rw [← preimage_diamond_toSubtype]
  exact hz

/-! ### Two relations on a causally convex open set -/

/-- Global hyperbolicity of `W` sees the relation `≤_W` only. -/
theorem globallyHyperbolicOn_of_agree {C' : Causality M} {W : Opens M} (h : ∀ x y, C.le W x y ↔ C'.le W x y)
    (hG : C.GloballyHyperbolicOn W) : C'.GloballyHyperbolicOn W := by
  refine ⟨fun x y a b ↦ hG.1 ((h x y).2 a) ((h y x).2 b), fun p q ↦ ?_⟩
  have e : C'.diamond W p q = C.diamond W p q := by ext z; rw [mem_diamond, mem_diamond, h, h]
  rw [e]
  exact hG.2 p q

/-- On an open `V` causally convex in `B`, `≤_B` is `≤_V`. -/
theorem CausallyConvexIn.le_iff {V B : Opens M} (hC : C.CausallyArcConnectedOn B)
    (hV : C.CausallyConvexIn (V : Set M) B) {x y : M} (hx : x ∈ V) (hy : y ∈ V) : C.le B x y ↔ C.le V x y := by
  refine ⟨fun h ↦ ?_, C.le_mono hV.1⟩
  obtain ⟨c, hc, rfl, rfl⟩ := (hC B le_rfl x y).1.1 h
  have h1 : C.CausalCurveOn V c 0 1 := CurveOn.restrict hc le_rfl le_rfl hV.1 fun t ht ↦
    hV.2 _ hx _ hy (mem_diamond.2 ⟨hc.le_of_le le_rfl ht.1 ht.2, hc.le_of_le ht.1 ht.2 le_rfl⟩)
  exact h1.le_of_le le_rfl zero_le_one le_rfl

/-- Causally convex in `V`, itself causally convex in `B`. -/
theorem CausallyConvexIn.trans {A V B : Opens M} (hC : C.CausallyArcConnectedOn B)
    (hA : C.CausallyConvexIn (A : Set M) V) (hV : C.CausallyConvexIn (V : Set M) B) :
    C.CausallyConvexIn (A : Set M) B := by
  refine ⟨hA.1.trans hV.1, fun x hx y hy z hz ↦ ?_⟩
  have hzV := hV.2 x (hA.1 hx) y (hA.1 hy) hz
  obtain ⟨h1, h2⟩ := mem_diamond.1 hz
  exact hA.2 x hx y hy (mem_diamond.2 ⟨(hV.le_iff hC (hA.1 hx) hzV).1 h1, (hV.le_iff hC hzV (hA.1 hy)).1 h2⟩)

/-! ### A causally convex open set that does not contain the Cauchy surface -/

/-- **`S` a Cauchy surface of `B`, `V` causally convex in `B`; the points of `S` related to a point of `V` are in `V`. Then `S` is
a Cauchy surface of `V`.** The proof is that of `IsCauchySurfaceOn.of_causallyConvexIn`, where `S ⊆ V`. -/
theorem IsCauchySurfaceOn.of_causallyConvexIn_of_related [T1Space M] [SecondCountableTopology M] {V B : Opens M}
    (hS : C.IsCauchySurfaceOn B S) (hV : C.CausallyConvexIn (V : Set M) B)
    (hSV : ∀ s ∈ S, ∀ x ∈ V, C.le B s x ∨ C.le B x s → s ∈ V) : C.IsCauchySurfaceOn V S := by
  intro I c hc
  have hVB : V ≤ B := hV.1
  obtain ⟨I₀, hI₀I, ρ, hne, ho, htf, hρm, hρmono, hρid, hρc, -⟩ :=
    exists_tailFree_retraction hc.1.nonempty hc.1.ordConnected
      (fun a ha b hb => CurveOn.continuousOn C.isRelFamily_le (hc.1.curve a ha b hb))
  have hc₀ : C.Inextensible V I₀ c := hc.of_retraction hI₀I hne ho hρm hρmono hρid hρc
  obtain ⟨J, γ, ψ, hγ, -, hψ, -, hmaps, hoc, heq⟩ :=
    exists_subArc_of_tailFree (hc₀.1.mono_opens hVB) htf
  obtain ⟨_, ⟨⟨u, hu, rfl⟩, huS⟩, huniq⟩ := hS J γ hγ
  have huV : γ u ∈ V := by
    obtain ⟨t, ht⟩ := hne
    have hctV : γ (ψ t) ∈ V := by rw [heq t ht]; exact hc₀.1.mem ht
    refine hSV _ huS _ hctV ?_
    rcases le_total u (ψ t) with h | h
    · exact .inl (hγ.1.le_of_le hu (hmaps ht) h)
    · exact .inr (hγ.1.le_of_le (hmaps ht) hu h)
  have hle : ∀ y ∈ c '' I ∩ S, y = γ u := by
    rintro _ ⟨⟨t, ht, rfl⟩, htS⟩
    refine huniq _ ⟨⟨ψ (ρ t), hmaps (hρm ht), ?_⟩, htS⟩
    rw [heq _ (hρm ht), hρc t ht]
  suffices hmeet : ∃ t ∈ I₀, γ u = c t by
    obtain ⟨t, ht, he⟩ := hmeet
    exact ⟨γ u, ⟨⟨t, hI₀I ht, he.symm⟩, huS⟩, hle⟩
  by_contra hno
  push Not at hno
  refine hc₀.2 ⟨{v | ∃ t ∈ I₀, v ∈ uIcc u (ψ t)}, γ, ⟨?_, ?_, ?_⟩,
    ⟨ψ, hψ, fun t ht => ⟨t, ht, right_mem_uIcc⟩, hoc, heq⟩, ⟨u, ?_, hno⟩⟩
  · obtain ⟨t, ht⟩ := hne
    exact ⟨u, t, ht, left_mem_uIcc⟩
  · refine ordConnected_of_uIcc_subset_left (x := u) ?_
    rintro v ⟨t, ht, hv⟩ w hw
    exact ⟨t, ht, uIcc_subset_uIcc left_mem_uIcc hv hw⟩
  · have hK : ∀ v, (∃ t ∈ I₀, v ∈ uIcc u (ψ t)) → v ∈ J ∧ γ v ∈ V := by
      rintro v ⟨t, ht, hv⟩
      have hvJ : v ∈ J := hγ.1.ordConnected.uIcc_subset hu (hmaps ht) hv
      refine ⟨hvJ, ?_⟩
      have hctV : γ (ψ t) ∈ (V : Set M) := by rw [heq t ht]; exact hc₀.1.mem ht
      rcases mem_uIcc.1 hv with h | h
      · exact hV.2 _ huV _ hctV (mem_diamond.2
          ⟨hγ.1.le_of_le hu hvJ h.1, hγ.1.le_of_le hvJ (hmaps ht) h.2⟩)
      · exact hV.2 _ hctV _ huV (mem_diamond.2
          ⟨hγ.1.le_of_le (hmaps ht) hvJ h.1, hγ.1.le_of_le hvJ hu h.2⟩)
    have hKo : OrdConnected {v | ∃ t ∈ I₀, v ∈ uIcc u (ψ t)} := by
      refine ordConnected_of_uIcc_subset_left (x := u) ?_
      rintro v ⟨t, ht, hv⟩ w hw
      exact ⟨t, ht, uIcc_subset_uIcc left_mem_uIcc hv hw⟩
    intro a ha b hb
    exact CurveOn.restrict (hγ.1.curve a (hK a ha).1 b (hK b hb).1) le_rfl le_rfl hVB
      fun v hv => (hK v (hKo.out ha hb hv)).2
  · obtain ⟨t, ht⟩ := hne
    exact ⟨t, ht, left_mem_uIcc⟩

/-! ### The region -/

variable [T2Space M] [SecondCountableTopology M]

omit [SecondCountableTopology M] in
/-- `J⁺(B)` is closed for a closed part `B` of a Cauchy surface. -/
theorem isClosed_Jplus_of_subset_cauchy (hG : C.GloballyHyperbolic) (hT : C.Tarentin) (hN : C.ChronalNeighbours)
    (hK : C.CompactSlabs ⊤ S) {B : Set M} (hB : IsClosed B) (hBS : B ⊆ S) : IsClosed (C.Jplus ⊤ B) := by
  refine isClosed_of_closure_subset fun x hx ↦ ?_
  obtain ⟨q, -, hxq⟩ := hN.2 ⊤ x trivial
  have hc : IsCompact (C.Jminus ⊤ {q} ∩ C.Jplus ⊤ S ∩ B) := (hK q).1.inter_right hB
  have hcl := (hG.isClosed_le_and_isClosed_J hT).2 _ hc
  have h1 : x ∈ closure (C.Jplus ⊤ (C.Jminus ⊤ {q} ∩ C.Jplus ⊤ S ∩ B)) := by
    refine mem_closure_iff.2 fun N hNo hxN ↦ ?_
    obtain ⟨y, ⟨hyN, hyq⟩, b, hb, hby⟩ := mem_closure_iff.1 hx _ (hNo.inter (C.isOpen_lt_left ⊤ q)) ⟨hxN, hxq⟩
    exact ⟨y, hyN, b, ⟨⟨⟨q, rfl, C.le_trans hby (C.le_of_lt hyq)⟩, b, hBS hb, C.le_refl trivial⟩, hb⟩, hby⟩
  obtain ⟨b, hb, hbx⟩ := hcl.1.closure_subset h1
  exact ⟨b, hb.2, hbx⟩

variable {O L : Opens M} {p : M}

/-- The points of `S` below a frontier point `p ∈ L ∩ J⁺(S)` of `O` with (4.65) are in `O`, for `S ∩ L ⊆ O`. -/
theorem mem_of_le_of_spacelike (hG : C.GloballyHyperbolic) (hT : C.Tarentin) (hC : C.CausallyArcConnected)
    (hP : C.PushUp) (hN : C.ChronalNeighbours) (hS : C.IsCauchySurface S) (hSO : S ∩ L ⊆ O)
    (hO : C.IsCauchySurfaceOn O S) (hp : p ∈ frontier (O : Set M)) (hpL : p ∈ L) (hpS : p ∈ C.Jplus ⊤ S)
    (h310 : C.Jminus ⊤ {p} ∩ frontier (O : Set M) ∩ C.Jplus ⊤ S ⊆ {p}) {b : M} (hb : b ∈ S) (hbp : C.le ⊤ b p) :
    b ∈ O := by
  by_contra hbO
  have hK := compactSlabs_of_isCauchySurface hG hC hP hN hS
  have hac := hS.isAcausalOn_of_t1_secondCountable hC
  have hpO : p ∉ O := fun h ↦ (O.isOpen.frontier_eq ▸ hp).2 h
  have hpS' : p ∉ S := fun h ↦ hpO (hSO ⟨h, hpL⟩)
  -- `b` is not in the frontier of `O`, by (4.65)
  have hbcl : b ∉ closure (O : Set M) := fun h ↦ hpS' (by
    have : b = p := h310 ⟨⟨⟨p, rfl, hbp⟩, O.isOpen.frontier_eq ▸ ⟨h, hbO⟩⟩, b, hb, C.le_refl trivial⟩
    exact this ▸ hb)
  obtain ⟨q, -, hpq⟩ := hN.2 ⊤ p trivial
  -- `K`, the part of `S` in the closure of `O` and in the past of `q`, is compact, so `J⁻(K)` is closed
  have hc : IsCompact (C.Jminus ⊤ {q} ∩ C.Jplus ⊤ S ∩ (closure S ∩ closure (O : Set M))) :=
    (hK q).1.inter_right (isClosed_closure.inter isClosed_closure)
  have hSc : closure S ⊆ S := fun x hx ↦ (show C.IsCauchySurfaceOn ⊤ S from hS).closure_inter_subset
    (globallyHyperbolicOn_top.2 hG) hC (chronalNeighboursOn_top.2 hN) ⟨hx, trivial⟩
  have hcl := ((hG.isClosed_le_and_isClosed_J hT).2 _ hc).2
  have hbK : b ∉ C.Jminus ⊤ (C.Jminus ⊤ {q} ∩ C.Jplus ⊤ S ∩ (closure S ∩ closure (O : Set M))) := by
    rintro ⟨k, hk, hbk⟩
    exact hbcl (hac b hb k (hSc hk.2.1) hbk ▸ hk.2.2)
  obtain ⟨z, hz, hzb⟩ := hN.1 ⟨_, hcl.isOpen_compl⟩ b hbK
  have hzb := C.lt_mono le_top hzb
  have hzp : C.lt ⊤ z p := (pushUp_iff.1 hP ⊤).1 hzb hbp
  -- a point `x` of `O` near `p`, in `J⁺(S)`
  obtain ⟨p', -, hp'⟩ := hN.1 ⊤ p trivial
  have hpI : p ∈ C.Iplus ⊤ S := hS.mem_Iplus_of_mem_Jplus_diff hG.1 hC hP ⟨p', p, rfl, hp'⟩ ⟨hpS, hpS'⟩
  obtain ⟨x, ⟨⟨hzx, hxq⟩, hxS⟩, hxO⟩ := mem_closure_iff.1 hp.1 _
    (((C.isOpen_lt_right ⊤ z).inter (C.isOpen_lt_left ⊤ q)).inter isOpen_Iplus) ⟨⟨hzp, hpq⟩, hpI⟩
  obtain ⟨s, hs, hzs, hsx⟩ := exists_mem_between_of_isCauchySurfaceOn hG.1
    (CausallyArcConnectedOn.joinedByCurvesOn (B := ⊤) hC) hS ⟨b, hb, C.le_of_lt hzb⟩ (Iplus_subset_Jplus hxS) (C.le_of_lt hzx)
  -- `s ∈ O`: the dual of `le_of_mem_Jminus`
  have hsO : s ∈ O := C.le_mem_left (le_of_mem_Jminus (C := C.dual) (U₁ := ⊤) (fun _ _ h h' ↦ hG.1 h' h)
    (dual_causallyArcConnectedOn.2 hC) (dual_isCauchySurfaceOn.2 hS) le_top (dual_isCauchySurfaceOn.2 hO) hxO hsx
    ⟨s, hs, C.le_refl trivial⟩)
  exact hz ⟨s, ⟨⟨⟨q, rfl, C.le_trans hsx (C.le_of_lt hxq)⟩, s, hs, C.le_refl trivial⟩, subset_closure hs,
    subset_closure hsO⟩, hzs⟩

/-- **The part of the spacetime that depends on `S ∩ L` only.** `M` is globally hyperbolic with Cauchy surface `S`; `O ⊆ L` are open,
`S ∩ L ⊆ O` and `S` is a Cauchy surface of `O`; `p ∈ ∂O ∩ L` is in the future of `S`, with (4.65). There is an open `W`, causally
convex, with `O ⊆ W`, `S ∩ W ⊆ O` and `p` in the future of `S` in `W`, of which `S` is a Cauchy surface. -/
theorem exists_region (hG : C.GloballyHyperbolic) (hT : C.Tarentin) (hC : C.CausallyArcConnected)
    (hP : C.PushUp) (hN : C.ChronalNeighbours) (hS : C.IsCauchySurface S) (hOL : O ≤ L) (hSO : S ∩ L ⊆ O)
    (hO : C.IsCauchySurfaceOn O S) (hp : p ∈ frontier (O : Set M)) (hpL : p ∈ L) (hpS : p ∈ C.Jplus ⊤ S)
    (h310 : C.Jminus ⊤ {p} ∩ frontier (O : Set M) ∩ C.Jplus ⊤ S ⊆ {p}) :
    ∃ W : Opens M, C.CausallyConvexIn (W : Set M) ⊤ ∧ O ≤ W ∧ p ∈ C.Jplus W S ∧ S ∩ W ⊆ O ∧ C.IsCauchySurfaceOn W S := by
  have hK := compactSlabs_of_isCauchySurface hG hC hP hN hS
  have hac := hS.isAcausalOn_of_t1_secondCountable hC
  have hSc : closure S ⊆ S := fun x hx ↦ (show C.IsCauchySurfaceOn ⊤ S from hS).closure_inter_subset
    (globallyHyperbolicOn_top.2 hG) hC (chronalNeighboursOn_top.2 hN) ⟨hx, trivial⟩
  have hB : IsClosed (S ∩ (L : Set M)ᶜ) := (isClosed_of_closure_subset hSc).inter L.isOpen.isClosed_compl
  have c1 := isClosed_Jplus_of_subset_cauchy hG hT hN hK hB inter_subset_left
  have c2 := isClosed_Jplus_of_subset_cauchy (C := C.dual) (dual_globallyHyperbolic.2 hG) (dual_tarentin.2 hT)
    (dual_chronalNeighbours.2 hN) (fun q ↦ ⟨(hK q).2, (hK q).1⟩) hB inter_subset_left
  let W : Opens M := ⟨(C.Jplus ⊤ (S ∩ (L : Set M)ᶜ))ᶜ ∩ (C.Jminus ⊤ (S ∩ (L : Set M)ᶜ))ᶜ,
    c1.isOpen_compl.inter c2.isOpen_compl⟩
  have hSW : S ∩ W ⊆ L := fun x hx ↦ by
    by_contra hxL
    exact hx.2.1 ⟨x, ⟨hx.1, hxL⟩, C.le_refl trivial⟩
  have hconv : C.CausallyConvexIn (W : Set M) ⊤ := ⟨subset_univ _, fun x hx y hy z hz ↦ by
    obtain ⟨h1, h2⟩ := mem_diamond.1 hz
    exact ⟨fun ⟨b, hb, h⟩ ↦ hy.1 ⟨b, hb, C.le_trans h h2⟩, fun ⟨b, hb, h⟩ ↦ hx.2 ⟨b, hb, C.le_trans h1 h⟩⟩⟩
  have hOW : O ≤ W := fun x hx ↦ by
    refine ⟨fun ⟨b, hb, h⟩ ↦ hb.2 (hOL ?_), fun ⟨b, hb, h⟩ ↦ hb.2 (hOL ?_)⟩
    · exact C.le_mem_left (le_of_mem_Jminus (C := C.dual) (U₁ := ⊤) (fun _ _ h h' ↦ hG.1 h' h)
        (dual_causallyArcConnectedOn.2 hC) (dual_isCauchySurfaceOn.2 hS) le_top (dual_isCauchySurfaceOn.2 hO) hx h
        ⟨b, hb.1, C.le_refl trivial⟩)
    · exact C.le_mem_right (le_of_mem_Jminus (U₁ := ⊤) (fun _ _ h h' ↦ hG.1 h h') hC hS le_top hO hx h
        ⟨b, hb.1, C.le_refl trivial⟩)
  have hbO := fun {b : M} (hb : b ∈ S) (h : C.le ⊤ b p) ↦
    mem_of_le_of_spacelike hG hT hC hP hN hS hSO hO hp hpL hpS h310 hb h
  obtain ⟨s, hs, hsp⟩ := hpS
  have hpW : p ∈ W := by
    refine ⟨fun ⟨b, hb, h⟩ ↦ hb.2 (hOL (hbO hb.1 h)), fun ⟨b, hb, h⟩ ↦ ?_⟩
    have h1 := hac s hs b hb.1 (C.le_trans hsp h)
    subst h1
    exact hb.2 (hG.1 h hsp ▸ hpL)
  refine ⟨W, hconv, hOW, ⟨s, hs, (hconv.le_iff hC (hOW (hbO hs hsp)) hpW).1 hsp⟩, fun x hx ↦ hSO ⟨hx.1, hSW hx⟩, ?_⟩
  refine IsCauchySurfaceOn.of_causallyConvexIn_of_related hS hconv fun s hs x hx h ↦ ?_
  refine hOW (hSO ⟨hs, ?_⟩)
  by_contra hsL
  rcases h with h | h
  · exact hx.1 ⟨s, ⟨hs, hsL⟩, h⟩
  · exact hx.2 ⟨s, ⟨hs, hsL⟩, h⟩

/-- **`exists_region` in an open `U` of `M`.** -/
theorem exists_regionOn {U : Opens M} (hG : C.GloballyHyperbolicOn U) (hT : C.TarentinOn U)
    (hC : C.CausallyArcConnectedOn U) (hP : C.PushUpOn U) (hN : C.ChronalNeighboursOn U)
    (hS : C.IsCauchySurfaceOn U S) (hOL : O ≤ L) (hLU : L ≤ U) (hSO : S ∩ L ⊆ O) (hO : C.IsCauchySurfaceOn O S)
    (hp : p ∈ frontier (O : Set M)) (hpL : p ∈ L) (hpS : p ∈ C.Jplus U S)
    (h310 : C.Jminus U {p} ∩ frontier (O : Set M) ∩ C.Jplus U S ⊆ {p}) :
    ∃ W : Opens M, C.CausallyConvexIn (W : Set M) U ∧ O ≤ W ∧ p ∈ C.Jplus W S ∧ S ∩ W ⊆ O ∧ C.IsCauchySurfaceOn W S := by
  have hpU := hLU hpL
  have hfr : frontier (traceOpens U O : Set U) = Subtype.val ⁻¹' frontier (O : Set M) :=
    (U.isOpen.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage continuous_subtype_val _).symm
  have hsing : (Subtype.val ⁻¹' {p} : Set U) = {⟨p, hpU⟩} := by ext x; exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  obtain ⟨W, h1, h2, h3, h4, h5⟩ := exists_region (C := (C.restrict U).toSubtype) (S := Subtype.val ⁻¹' S)
    (O := traceOpens U O) (L := traceOpens U L) (p := ⟨p, hpU⟩) (globallyHyperbolicOn_iff_toSubtype.1 hG)
    (tarentinOn_iff_toSubtype.1 hT) (causallyArcConnectedOn_iff_toSubtype.1 hC) (pushUpOn_iff_toSubtype.1 hP)
    (chronalNeighboursOn_iff_toSubtype.1 hN) (isCauchySurfaceOn_iff_toSubtype.1 hS) (fun _ hx ↦ hOL hx)
    (fun _ hx ↦ hSO hx) ((isCauchySurfaceOn_iff_traceOpens (hOL.trans hLU)).1 hO) (by rw [hfr]; exact hp) hpL
    (by rw [← preimage_Jplus_toSubtype]; exact hpS)
    (by rw [← hsing, ← preimage_Jminus_toSubtype, ← preimage_Jplus_toSubtype, hfr]; exact fun _ hx ↦ h310 hx)
  have e : traceOpens U (imageOpens W) = W := by ext z; exact val_mem_imageOpens
  refine ⟨imageOpens W, causallyConvexIn_imageOpens h1, fun x hx ↦ ⟨⟨x, hLU (hOL hx)⟩, h2 hx, rfl⟩,
    ?_, ?_, (isCauchySurfaceOn_iff_traceOpens (imageOpens_le W)).2 (by rw [e]; exact h5)⟩
  · obtain ⟨s, hs, hsp⟩ := h3
    exact ⟨s, hs, (restrict_toSubtype_le_iff (imageOpens_le W) s ⟨p, hpU⟩).1 (by rw [e]; exact hsp)⟩
  · rintro _ ⟨hxS, x, hx, rfl⟩
    exact h4 ⟨hxS, hx⟩

end Causality

end Causal
