import Lorentz.QuasilinearLocal.Theorems
import Lorentz.QuasilinearUniqueness
import Lorentz.StructureGlue.Descent
import Mathlib.Analysis.Convex.PartitionOfUnity

/-!
# The glued solution of ERS, Theorem 4.82

Programme target T-loc-quasilinear-glued-restart (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked in this file.**
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, `:1114–1139`.

> We can now define $u_3 : U_3 \to \R$, $U_3 := U_1 \cup D\Sigma_V$, $u_3(x) := u_1(x)$ for $x \in U_1$ and $u_3(x) := u_2(x)$ for
> $x \in D\Sigma_V$. This is well defined since the region below the graph of $f$ in the chart $\psi$ lies in $A$, where $u_1$ and
> $u_2$ agree. It is easy to see that $u_3 : U_3 \to \R$ is a GHD the domain of which contains that of the MGHD $u_1 : U_1 \to \R$. (`:1138`)

* `Causal.Causality.exists_enlargement`: `U` globally hyperbolic with Cauchy surface `S`, `A ⊆ U` open with the same Cauchy surface and a frontier point
  in `U`. There is a frontier point `p ∈ U` such that every neighbourhood of `p` allows an enlargement of `A` in it. No metric.
* `exists_timeOrientation_sup`: two time orientations of `g(u, du)` on `U` and on `W` that agree on `U ∩ W` have a common one on `U ∪ W`.
* `WaveData.IsGHD.isPreconnected_domain`: the domain of a GHD of data on a connected `S` is connected.
* `WaveData.IsGHD.sup`: if `(U, u)`, `(W, u)` and `(U ∩ W, u)` are GHDs, so is `(U ∪ W, u)`.
* `WaveData.exists_extension`: **the extension**: `U₂ ⊄ U₁`, two GHDs, `U₁` on one side of its boundary off `closure S`: then `(U₁, u₁)` has a strictly larger
  GHD, which extends it.

## Hypothesis checklist

| paper | here |
|---|---|
| `g`, `F` smooth, `F(0, 0) = 0` | ✓ smooth; `F(0, 0) = 0` ⚠ not asked; `g` Lorentzian along the solutions only |
| two GHDs of the same data on a connected `S` | ✓ `IsGHD`, `[PreconnectedSpace Sig]`; `S` may be empty |
| (4.83) | ⚠ weakened to what is used, `Causal.Causality.OneSidedBoundary U₁ (closure S)` |

## Differences from the paper's proof

* `:1134–1138`: the slice `Σ` and its domain of dependence are not used. An enlargement of `A` in `U₂` exists near the point `p` with (4.85) itself. As in
  the paper, no uniqueness for the equation is used after Theorem 4.64.
* `:1138`, « it is easy to see »: that `U₃` is globally hyperbolic is `Causal.Causality.globallyHyperbolicOn_sup`, from `U₁ ∩ V' = A`.

## SCOPE (disclosed)

* `exists_timeOrientation_sup` is the case of two open sets of `V` of the descent of time orientations,
  `Lorentz.exists_timeOrientation_of_orientationsAgree` (`Lorentz.StructureGlue.Descent`), proved directly.
* `exists_extension` is not the restart `Causal.GluedRestartAt` of lean-causal's Theorem 4.82: it gives one `O`, for two GHDs, and not one in every neighbourhood of the point; in the proof `O` contains `A` and is larger than `A` only near one frontier point.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open Causal.GluingGeneric (traceOpens)
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

/-! ### An enlargement near a frontier point, without a metric -/

namespace Causal.Causality

universe u

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] {C : Causality M} {S : Set M}

private theorem exists_enlargement_future (hG : C.GloballyHyperbolic) (hC : C.CausallyArcConnected) (hP : C.PushUp)
    (hN : C.ChronalNeighbours) (hS : C.IsCauchySurface S) {A : Opens M} (hSA : S ⊆ A) (hA : C.IsCauchySurfaceOn A S) {q : M}
    (hq : q ∈ frontier (A : Set M)) (hqS : q ∈ C.Jplus ⊤ S) :
    ∃ p ∈ frontier (A : Set M), ∀ N ∈ 𝓝 p, ∃ A' : Opens M, A < A' ∧ (A' : Set M) ⊆ A ∪ N ∧
      C.CausallyConvexIn (A' : Set M) ⊤ ∧ C.IsCauchySurfaceOn A' S := by
  have hT : C.Tarentin := hN.tarentin
  obtain ⟨p, hp, hp'⟩ := exists_spacelike_boundary_point (C := C) (W := ⊤) (S := S) hG.1
    (fun x _ ↦ inter_subset_left.trans ((hG.isClosed_le_and_isClosed_J hT).2 _ isCompact_singleton).2.closure_subset)
    isClosed_frontier ⟨hqS, hq⟩ (compactSlabs_of_isCauchySurface hG hC hP hN hS q).1
  refine ⟨p, hp.2, fun N hNp ↦ ?_⟩
  obtain ⟨A', -, h1, h2, h3, -, h5⟩ := exists_cauchy_slice_future_of_isCauchySurface hG hC hP hN hSA hS hA hp.2 hp.1.2 hp'.subset hNp
  exact ⟨A', h1, h2, h3, h5⟩

private theorem exists_enlargement_top (hG : C.GloballyHyperbolic) (hC : C.CausallyArcConnected) (hP : C.PushUp)
    (hN : C.ChronalNeighbours) (hS : C.IsCauchySurface S) {A : Opens M} (hSA : S ⊆ A) (hA : C.IsCauchySurfaceOn A S)
    (hq : (frontier (A : Set M)).Nonempty) :
    ∃ p ∈ frontier (A : Set M), ∀ N ∈ 𝓝 p, ∃ A' : Opens M, A < A' ∧ (A' : Set M) ⊆ A ∪ N ∧
      C.CausallyConvexIn (A' : Set M) ⊤ ∧ C.IsCauchySurfaceOn A' S := by
  obtain ⟨q, hq⟩ := hq
  rcases IsCauchySurfaceOn.mem_Jplus_union_Jminus (W := ⊤) hS (q := q) trivial with h | h
  · exact exists_enlargement_future hG hC hP hN hS hSA hA hq h
  · obtain ⟨p, hp, H⟩ := exists_enlargement_future (C := C.dual) (dual_globallyHyperbolic.2 hG) (dual_causallyArcConnectedOn.2 hC)
      (dual_pushUp.2 hP) (dual_chronalNeighbours.2 hN) (dual_isCauchySurfaceOn.2 hS) hSA (dual_isCauchySurfaceOn.2 hA) hq h
    refine ⟨p, hp, fun N hNp ↦ ?_⟩
    obtain ⟨A', h1, h2, h3, h4⟩ := H N hNp
    exact ⟨A', h1, h2, dual_causallyConvexIn.1 h3, dual_isCauchySurfaceOn.1 h4⟩

/-- **An enlargement of a development inside a larger one, near one of its frontier points.** `U` is globally hyperbolic with Cauchy surface `S`; `A ⊆ U` is open,
contains `S`, has `S` as Cauchy surface, and has a frontier point in `U`. Then it has a frontier point `p ∈ U` such that for every neighbourhood `N` of `p` there is
an open `A'`, `A ⊊ A' ⊆ A ∪ N`, causally convex in `U`, globally hyperbolic, with Cauchy surface `S`. In the proof `p` is a point with (4.85). -/
theorem exists_enlargement {U A : Opens M} (hG : C.GloballyHyperbolicOn U) (hC : C.CausallyArcConnectedOn U) (hP : C.PushUpOn U)
    (hN : C.ChronalNeighboursOn U) (hS : C.IsCauchySurfaceOn U S) (hAU : A ≤ U) (hSA : S ⊆ A) (hA : C.IsCauchySurfaceOn A S)
    (hq : (frontier (A : Set M) ∩ U).Nonempty) :
    ∃ p ∈ frontier (A : Set M) ∩ U, ∀ N ∈ 𝓝 p, ∃ A' : Opens M, A < A' ∧ (A' : Set M) ⊆ A ∪ N ∧
      C.CausallyConvexIn (A' : Set M) U ∧ C.GloballyHyperbolicOn A' ∧ C.IsCauchySurfaceOn A' S := by
  have hfr : frontier (traceOpens U A : Set U) = Subtype.val ⁻¹' frontier (A : Set M) :=
    (U.isOpen.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage continuous_subtype_val _).symm
  obtain ⟨q, hq, hqU⟩ := hq
  obtain ⟨p, hp, H⟩ := exists_enlargement_top (C := (C.restrict U).toSubtype) (S := Subtype.val ⁻¹' S) (A := traceOpens U A)
    (globallyHyperbolicOn_iff_toSubtype.1 hG) (causallyArcConnectedOn_iff_toSubtype.1 hC) (pushUpOn_iff_toSubtype.1 hP)
    (chronalNeighboursOn_iff_toSubtype.1 hN) (isCauchySurfaceOn_iff_toSubtype.1 hS) (fun _ hx ↦ hSA hx)
    ((isCauchySurfaceOn_iff_traceOpens hAU).1 hA) ⟨⟨q, hqU⟩, by rw [hfr]; exact hq⟩
  rw [hfr] at hp
  refine ⟨p, ⟨hp, p.2⟩, fun N hNp ↦ ?_⟩
  obtain ⟨A', h1, h2, h3, h4⟩ := H _ (continuous_subtype_val.continuousAt.preimage_mem_nhds hNp)
  have e : traceOpens U (imageOpens A') = A' := by ext z; exact val_mem_imageOpens
  have h3' := causallyConvexIn_imageOpens h3
  refine ⟨imageOpens A', lt_of_le_of_ne (fun x hx ↦ ⟨⟨x, hAU hx⟩, h1.le hx, rfl⟩) fun h ↦ ?_, ?_, h3',
    .of_causallyConvexIn hC hG h3', (isCauchySurfaceOn_iff_traceOpens (imageOpens_le A')).2 (by rw [e]; exact h4)⟩
  · rw [h, e] at h1
    exact lt_irrefl _ h1
  · rintro _ ⟨x, hx, rfl⟩
    exact h2 hx

end Causal.Causality

namespace Lorentz

namespace Quasilinear

universe u v w

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → (V →L[ℝ] ℝ) → ℝ}

/-! ### Gluing two time orientations -/

omit [FiniteDimensional ℝ V] in
/-- **Two time orientations of `g(u, du)`, on `U` and on `W`, that agree on `U ∩ W`, come from one on `U ∪ W`.** -/
theorem exists_timeOrientation_sup {u : V → ℝ} {U W : Opens V} (h : IsHyperbolicOn g u (U ⊔ W)) {hU : IsHyperbolicOn g u U}
    {hW : IsHyperbolicOn g u W} (σ : TimeOrientation (metric hU)) (τ : TimeOrientation (metric hW))
    (ho : ∀ x ∈ U ⊓ W, SameOrientationAt σ τ x) :
    ∃ ρ : TimeOrientation (metric h), (∀ x ∈ U, SameOrientationAt σ ρ x) ∧ ∀ x ∈ W, SameOrientationAt τ ρ x := by
  classical
  -- the cone of `σ` at the points of `U`, that of `τ` at the points of `W`
  let t : (U ⊔ W : Opens V) → Set V := fun x ↦ {v | (∀ hx : x.1 ∈ U, σ.IsFutureTimelike (x := ⟨x, hx⟩) v) ∧
    ∀ hx : x.1 ∈ W, τ.IsFutureTimelike (x := ⟨x, hx⟩) v}
  have hconv : ∀ x, Convex ℝ (t x) := fun x v hv w hw a b ha hb hab ↦
    ⟨fun hx ↦ σ.convex_isFutureTimelike ⟨x, hx⟩ (hv.1 hx) (hw.1 hx) ha hb hab,
      fun hx ↦ τ.convex_isFutureTimelike ⟨x, hx⟩ (hv.2 hx) (hw.2 hx) ha hb hab⟩
  -- on `U ∩ W` the two cones are equal
  have key : ∀ x (hx₁ : x ∈ U) (hx₂ : x ∈ W) (v : V),
      σ.IsFutureTimelike (x := ⟨x, hx₁⟩) v ↔ τ.IsFutureTimelike (x := ⟨x, hx₂⟩) v := by
    intro x hx₁ hx₂ v
    obtain ⟨_, _, n, hn₁, hn₂⟩ := ho x ⟨hx₁, hx₂⟩
    have hB : IsLorentzForm (field g u x) := hU.lorentz x hx₁
    have a1 : field g u x n n < 0 := hn₁.1
    have a2 : field g u x (σ.field ⟨x, hx₁⟩ : V) n < 0 := hn₁.2
    have a3 : field g u x (τ.field ⟨x, hx₂⟩ : V) n < 0 := hn₂.2
    have b1 : field g u x (σ.field ⟨x, hx₁⟩ : V) (σ.field ⟨x, hx₁⟩ : V) < 0 := σ.timelike ⟨x, hx₁⟩
    have b2 : field g u x (τ.field ⟨x, hx₂⟩ : V) (τ.field ⟨x, hx₂⟩ : V) < 0 := τ.timelike ⟨x, hx₂⟩
    have ne : ∀ w : V, field g u x w w < 0 → w ≠ 0 := fun w h h0 ↦ by rw [h0] at h; simp at h
    have hs := hB.neg_of_same_cone a1 b1 (by rwa [hB.symm]) (ne _ b2) b2.le (by rwa [hB.symm])
    constructor
    · intro hv
      have h1 : field g u x v v < 0 := hv.1
      exact ⟨h1, hB.neg_of_same_cone b1 b2 hs (ne _ h1) h1.le hv.2⟩
    · intro hv
      have h1 : field g u x v v < 0 := hv.1
      exact ⟨h1, hB.neg_of_same_cone b2 b1 (by rwa [hB.symm]) (ne _ h1) h1.le hv.2⟩
  obtain ⟨X, hX⟩ := exists_continuous_forall_mem_convex_of_local hconv (by
    rintro ⟨x, hx⟩
    rcases hx with hx | hx
    · refine ⟨Subtype.val ⁻¹' (U : Set V), (U.isOpen.preimage continuous_subtype_val).mem_nhds hx,
        fun y ↦ if hy : y.1 ∈ U then (σ.field ⟨y, hy⟩ : V) else 0, ?_, fun y hy ↦ ?_⟩
      · rw [continuousOn_iff_continuous_restrict]
        refine (σ.continuous_field_opens_model.comp (f := fun y : (Subtype.val ⁻¹' (U : Set V) : Set (U ⊔ W : Opens V)) ↦
          (⟨y.1.1, y.2⟩ : U)) (by fun_prop)).congr fun y ↦ ?_
        exact (dif_pos (c := y.1.1 ∈ U) (t := fun hy ↦ (σ.field ⟨y.1.1, hy⟩ : V)) (e := fun _ ↦ 0) y.2).symm
      · have hy' : y.1 ∈ U := hy
        simp only [dif_pos hy']
        exact ⟨fun _ ↦ σ.isFutureTimelike_field _, fun hyW ↦ (key _ hy' hyW _).1 (σ.isFutureTimelike_field _)⟩
    · refine ⟨Subtype.val ⁻¹' (W : Set V), (W.isOpen.preimage continuous_subtype_val).mem_nhds hx,
        fun y ↦ if hy : y.1 ∈ W then (τ.field ⟨y, hy⟩ : V) else 0, ?_, fun y hy ↦ ?_⟩
      · rw [continuousOn_iff_continuous_restrict]
        refine (τ.continuous_field_opens_model.comp (f := fun y : (Subtype.val ⁻¹' (W : Set V) : Set (U ⊔ W : Opens V)) ↦
          (⟨y.1.1, y.2⟩ : W)) (by fun_prop)).congr fun y ↦ ?_
        exact (dif_pos (c := y.1.1 ∈ W) (t := fun hy ↦ (τ.field ⟨y.1.1, hy⟩ : V)) (e := fun _ ↦ 0) y.2).symm
      · have hy' : y.1 ∈ W := hy
        simp only [dif_pos hy']
        exact ⟨fun hyU ↦ (key _ hyU hy' _).2 (τ.isFutureTimelike_field _), fun _ ↦ τ.isFutureTimelike_field _⟩)
  let ρ : TimeOrientation (metric h) := .ofField X X.continuous fun x ↦ by
    rcases x.2 with hx | hx
    exacts [((hX x).1 hx).1, ((hX x).2 hx).1]
  exact ⟨ρ, fun x hx ↦ ⟨hx, .inl hx, X ⟨x, .inl hx⟩, (hX ⟨x, .inl hx⟩).1 hx, ρ.isFutureTimelike_field _⟩,
    fun x hx ↦ ⟨hx, .inr hx, X ⟨x, .inr hx⟩, (hX ⟨x, .inr hx⟩).2 hx, ρ.isFutureTimelike_field _⟩⟩

/-! ### The union of two developments -/

namespace WaveData

variable {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w}
  [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] [PreconnectedSpace Sig] {D : WaveData g K Sig}
  {u u₁ u₂ v : V → ℝ} {U W U₁ U₂ : Opens V}

variable (hg : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2))
include hg

/-- **The domain of a GHD of data on a connected `S` is connected**, as the paper asks of every solution (`ghd_02_19.tex:100`). -/
theorem IsGHD.isPreconnected_domain (h : D.IsGHD F U u) : IsPreconnected (U : Set V) := by
  haveI := FiniteDimensional.proper ℝ V
  obtain ⟨-, -, k, σ, -, -⟩ := id h
  exact Causal.Causality.isPreconnected_of_isCauchySurfaceOn_of_t1_secondCountable D.isPreconnected_surface h.2.1
    (h.ambient hg σ le_rfl).2

/-- **Two GHDs `(U, u)` and `(W, u)` of the same data, `S` connected, whose intersection is one, have a union that is one.** The time orientations of the two
need not agree: `S` being connected, one of them can be reversed. -/
theorem IsGHD.sup (h₁ : D.IsGHD F U u) (h₂ : D.IsGHD F W u) (h₁₂ : D.IsGHD F (U ⊓ W) u) : D.IsGHD F (U ⊔ W) u := by
  haveI := FiniteDimensional.proper ℝ V
  obtain ⟨-, -, k₁, σ, -, -⟩ := id h₁
  obtain ⟨-, -, k₂, τ₀, -, -⟩ := id h₂
  have hsol : D.Solves F (U ⊔ W) u := by
    have h := D.solves_solutionsGlue (F := F) {U, W} u (insert_nonempty _ _) (fun O hO ↦ hO.elim (fun h ↦ h ▸ h₁.1)
      fun h ↦ mem_singleton_iff.1 h ▸ h₂.1)
    rwa [sSup_pair] at h
  have k : IsHyperbolicOn g u (U ⊔ W) := hsol.1.isHyperbolicOn hg.continuous
  have hconn : IsPreconnected ((U ⊓ W : Opens V) : Set V) := h₁₂.isPreconnected_domain hg
  -- the two orientations, one reversed if necessary, agree on the connected `U ∩ W`
  obtain ⟨τ, hτ⟩ : ∃ τ : TimeOrientation (metric k₂), σ.SameFutureOn τ (U ⊓ W : Opens V) :=
    (TimeOrientation.sameFutureOn_or_reverse (σ₁ := σ) (σ₂ := τ₀) hconn subset_rfl le_rfl
      (agreeOn_metric fun _ _ ↦ rfl)).elim (fun H ↦ ⟨τ₀, H⟩) fun H ↦ ⟨τ₀.reverse, H⟩
  obtain ⟨ρ, -, -⟩ := exists_timeOrientation_sup k σ τ fun x hx ↦
    (sameOrientationAt_iff_sameFutureOn σ τ hx.1 hx.2 rfl).2 fun y a b hy ↦ hτ y a b (hy ▸ hx)
  -- GH and Cauchy for `ρ` on the three pieces
  obtain ⟨a₁, b₁⟩ := h₁.ambient hg ρ le_sup_left
  obtain ⟨a₂, b₂⟩ := h₂.ambient hg ρ le_sup_right
  obtain ⟨-, b₁₂⟩ := h₁₂.ambient hg ρ (inf_le_left.trans le_sup_left)
  have hlip := (metric_isCkMetric k hg (hsol.1.contDiffOn.of_le (by rfl))).isLocallyLipschitz_of_one_le
    (show ((1 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
  have hN := fun {O : Opens V} (hO : O ≤ U ⊔ W) ↦ (show ρ.ambientCausality.ChronalNeighboursOn O from fun O' hO' ↦
    ρ.ambientCausality_chronalNeighboursOn O' (hO'.trans hO))
  obtain ⟨-, -, c, d⟩ := Causal.Causality.globallyHyperbolicOn_sup (ρ.ambientCausality_absolutelyMinimalOn _) a₁ a₂
    (ρ.ambientCausality_causallyArcConnectedOn _) (ρ.ambientCausality_causallyArcConnectedOn _)
    (ρ.ambientCausality_pushUpOn hlip _) (ρ.ambientCausality_pushUpOn hlip _) (hN le_sup_left) (hN le_sup_right) b₁ b₂ b₁₂
  exact isGHD_of_isCauchySurfaceOn hg ρ hsol le_rfl (h₁.2.1.trans fun _ hx ↦ .inl hx) d c

variable (hF : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ F p.1 p.2))

/-- The domain of a development of empty data is empty; so a non-empty one has a point of `S`. -/
theorem IsGHD.surface_nonempty (h : D.IsGHD F U u) (hU : (U : Set V).Nonempty) : D.surface.Nonempty := by
  haveI := FiniteDimensional.proper ℝ V
  obtain ⟨-, -, k, σ, -, -⟩ := id h
  obtain ⟨x, hx⟩ := hU
  rcases (h.ambient hg σ le_rfl).2.mem_Jplus_union_Jminus hx with ⟨s, hs, -⟩ | ⟨s, hs, -⟩ <;> exact ⟨s, hs⟩

include hF

/-- **The extension of ERS, Theorem 4.82** (`ghd_02_19.tex:1114–1139`): `(U₁, u₁)` and `(U₂, u₂)` are GHDs of the same data on a connected `S`, `U₂ ⊄ U₁`, and `U₁`
is on one side of its boundary off `closure S`. Then there is an open `O ⊆ U₂`, not contained in `U₁`, and a GHD `u₃` of the data on `U₁ ∪ O`, equal to `u₁` on `U₁` and to
`u₂` on `O`. So a GHD that is not contained in `U₁` gives a strict extension of `u₁`. -/
theorem exists_extension (h₁ : D.IsGHD F U₁ u₁) (h₂ : D.IsGHD F U₂ u₂)
    (hone : Causal.Causality.OneSidedBoundary U₁ (closure D.surface)) (hnot : ¬ U₂ ≤ U₁) :
    ∃ (O : Opens V) (u₃ : V → ℝ), O ≤ U₂ ∧ U₁ < U₁ ⊔ O ∧ D.IsGHD F (U₁ ⊔ O) u₃ ∧ EqOn u₃ u₁ U₁ ∧ EqOn u₃ u₂ O := by
  haveI := FiniteDimensional.proper ℝ V
  obtain ⟨s₀, hs₀⟩ := h₂.surface_nonempty hg (by
    obtain ⟨x, hx, -⟩ := not_subset.1 hnot
    exact ⟨x, hx⟩)
  have hs₀' : s₀ ∈ (U₁ : Set V) ∩ U₂ := ⟨h₁.2.1 hs₀, h₂.2.1 hs₀⟩
  -- `A`, the component of `U₁ ∩ U₂` that contains `S`, is the maximal common GHD
  set A := Causal.componentOpens (U₁ ⊓ U₂) s₀
  obtain ⟨hA, hA₁, hu⟩ := (ers_theorem_4_64_component_smooth hg hF h₁ h₂ hs₀).1
  have hA₂ : D.IsGHD F A u₂ := hA₁.congr hu
  obtain ⟨-, -, k₂, σ₂, -, -⟩ := id h₂
  obtain ⟨a₂, b₂⟩ := h₂.ambient hg σ₂ le_rfl
  have hC₂ := σ₂.ambientCausality_causallyArcConnectedOn U₂
  have hN₂ := σ₂.ambientCausality_chronalNeighboursOn
  have hlip := (metric_isCkMetric k₂ hg (h₂.1.1.contDiffOn.of_le (by rfl))).isLocallyLipschitz_of_one_le
    (show ((1 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
  -- (4.84)
  obtain ⟨hne, hsub⟩ := Causal.Causality.frontier_connectedComponentIn_inter U₁.isOpen U₂.isOpen hs₀'
    (Causal.Causality.isPreconnected_of_isCauchySurfaceOn_of_t1_secondCountable D.isPreconnected_surface h₂.2.1 b₂) hnot
  -- (4.85), and the enlargements of `A` in `U₂`
  obtain ⟨p, hp, H⟩ := Causal.Causality.exists_enlargement a₂ hC₂ (σ₂.ambientCausality_pushUpOn hlip U₂) hN₂ b₂
    (hA.trans inf_le_right) hA₂.2.1 (hA₂.ambient hg σ₂ (hA.trans inf_le_right)).2 hne
  have hp₁ : p ∈ frontier (U₁ : Set V) := hsub hp
  have hpS : p ∉ closure D.surface := fun h ↦
    (U₁.isOpen.frontier_eq ▸ hp₁).2 (h₁.2.1 (b₂.closure_inter_subset a₂ hC₂ hN₂ ⟨h, hp.2⟩))
  -- (4.83)
  obtain ⟨N, hN, hNU, hNc⟩ := hone p ⟨hp₁, hpS⟩ _ (U₂.isOpen.mem_nhds hp.2)
  have hNA := Causal.Causality.inter_subset_connectedComponentIn (frontier_subset_closure hp.1) hN hNU hNc
  obtain ⟨O, hAO, hO, hconv, c, d⟩ := H N hN
  have hOU : O ≤ U₂ := hconv.1
  have hinf : U₁ ⊓ O = A := le_antisymm (fun x hx ↦ (hO hx.2).elim id fun h ↦ hNA ⟨h, hx.1⟩)
    (le_inf (hA.trans inf_le_left) hAO.le)
  -- the glued solution
  have e₁ := Causal.eqOn_glueSolutions_left U₁ u₁ u₂
  have e₂ : EqOn (Causal.glueSolutions U₁ u₁ u₂) u₂ O := Causal.eqOn_glueSolutions_right fun x hx ↦
    hu (show x ∈ A from hinf ▸ ⟨hx.2, hx.1⟩)
  have hO₂ : D.IsGHD F O u₂ := isGHD_of_isCauchySurfaceOn hg σ₂ h₂.1 hOU (hA₂.2.1.trans hAO.le) c d
  refine ⟨O, _, hOU, lt_of_le_of_ne le_sup_left fun h ↦ ?_, IsGHD.sup hg (h₁.congr e₁.symm) (hO₂.congr e₂.symm) ?_, e₁, e₂⟩
  · have : O ≤ U₁ := le_sup_right.trans h.symm.le
    rw [inf_eq_right.2 this] at hinf
    exact hAO.ne hinf.symm
  · rw [hinf]
    exact hA₁.congr fun x hx ↦ (e₁ (hA hx).1).symm

end WaveData

end Quasilinear

end Lorentz
