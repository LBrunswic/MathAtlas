import Lorentz.QuasilinearExistence.Theorems
import Lorentz.GluedRestart

/-!
# ERS, Theorem 4.77 and Remark 4.78: the unique maximal globally hyperbolic development

Programme target T-loc-quasilinear-umghd (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, `:1031–1049`.

> Assume that there exists a vector field $T$ on $\R^{d+1}$ such that $T$ is timelike with respect to $g^{\mu \nu}(u, d u)$ for all $u, d u$, where $g$ is as in \eqref{QuasilinearEq}
> and that initial data is posed on a connected hypersurface $S$ which has the property that every maximal integral curve of $T$ intersects $S$ at most once. Given such initial data,
> there then exists a \emph{unique maximal globally hyperbolic development} $u_{\max} : U_{\max} \to \R$, that is, a globally hyperbolic development $u_{\max} : U_{\max} \to \R$ with the
> property that for any other globally hyperbolic development $u : U \to \R$ of the same initial data we have $U \subseteq U_{\max}$ and $u_{\max}|_U = u$. (Theorem 4.77)

> We note that the above construction of a unique maximal globally hyperbolic development is always possible provided the property of global uniqueness holds. (Remark 4.78)

* `WaveData.IsUMGHD`: the unique maximal GHD; `IsUMGHD.unique`; `isUMGHD_tfae`: it is the MGHD of `:117` and `:1094`, when there is one.
* `WaveData.IsGHD.iSup_of_inf`: a union of GHDs of one function is a GHD, when the pairwise intersections are GHDs.
* `WaveData.exists_isUMGHD_iff`: **for any equation and any data on a connected `S`, a unique maximal GHD exists if and only if a GHD exists and the intersection of the domains of
  any two GHDs is connected.** By Theorem 4.64 the GHDs then agree on the intersections.
* `WaveData.ers_theorem_4_77_of_exists`: Theorem 4.77 for data that have a GHD. `WaveData.ers_theorem_4_77_of_localExistence`: from the cited local existence.
* `WaveData.ers_theorem_4_77_superluminal`: for a superluminal equation, `T = ∂₀`.

## Remark 4.78

« Global uniqueness » is, at `:847`, « the property that if `u₁`, `u₂` are two GHDs of the same initial data, then `u₁` and `u₂` agree on `U₁ ∩ U₂` ». The construction in the proof
of 4.77 uses it, and at `:1042` also Remark 4.67, which assumes that `U₁ ∩ U₂` is connected. So the remark holds as soon as the overlaps are connected, and this is what `exists_isUMGHD_iff`
states; the condition is also necessary, and by Theorem 4.64 it contains global uniqueness. In the paper's uses of the construction, Theorems 4.77, 4.79 and 4.80, the overlaps are connected: by
Lemma 4.70, and because `S` is acausal for `m`.

What the example `coreData_no_isUMGHD` (`LorentzValued`) shows: for **one** set of data, agreement of the values on `U₁ ∩ U₂` alone is not enough. The data there are special: all
their GHDs are restrictions of one function. If global uniqueness is asked for all data on `S`, or for all data of the equation, the remark is neither proved nor refuted here.

## Hypothesis checklist

| paper | here |
|---|---|
| `g` smooth, Lorentz metric valued; `F` smooth, `F(0, 0) = 0` (`:812`) | ✓ smooth; ⚠ weakened: Lorentzian along the solutions only; `F(0, 0) = 0` ⚠ not asked |
| `T` timelike for all `u`, `du` | ✓ `IsTimelikeField g T`, `T` of class C¹ |
| `S` a connected hypersurface | ✓ embedded, without boundary, `[ConnectedSpace Sig]` |
| every maximal integral curve of `T` meets `S` at most once | ✓ |
| a GHD exists (Theorem 4.75) | ⚠ named: `hex`, for the data at hand; or `LocalExistence g F` |

## SCOPE (disclosed)

* `nonempty_timeOrientation_iSup` is a case of `TimeOrientation.exists_timeOrientation_of_orientationsAgree` (`Lorentz.StructureGlue.Descent`), proved directly, for any family.
* « Superluminal » (`:102`): `m`-causal vectors are causal for `g(u, du)`, wherever `g` is Lorentzian.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.Quasilinear

universe u v w

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → (V →L[ℝ] ℝ) → ℝ}

/-! ### Gluing a family of time orientations -/

omit [FiniteDimensional ℝ V] in
/-- Where two time orientations of `g(u, du)` agree they have the same future timelike vectors. -/
theorem SameOrientationAt.isFutureTimelike_iff {u : V → ℝ} {U W : Opens V} {hU : IsHyperbolicOn g u U} {hW : IsHyperbolicOn g u W}
    {σ : TimeOrientation (metric hU)} {τ : TimeOrientation (metric hW)} {x : V} (ho : SameOrientationAt σ τ x) (hx₁ : x ∈ U) (hx₂ : x ∈ W) (v : V) :
    σ.IsFutureTimelike (x := ⟨x, hx₁⟩) v ↔ τ.IsFutureTimelike (x := ⟨x, hx₂⟩) v := by
  obtain ⟨_, _, n, hn₁, hn₂⟩ := ho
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

omit [FiniteDimensional ℝ V] in
/-- **Time orientations of `g(u, du)` on the members of a family, that agree on the intersections, give one on the union.** For two sets it is
`exists_timeOrientation_sup`. -/
theorem nonempty_timeOrientation_iSup {ι : Type*} {u : V → ℝ} {O : ι → Opens V} (h : IsHyperbolicOn g u (⨆ i, O i)) {hO : ∀ i, IsHyperbolicOn g u (O i)}
    (σ : ∀ i, TimeOrientation (metric (hO i))) (ho : ∀ i j, ∀ x ∈ O i ⊓ O j, SameOrientationAt (σ i) (σ j) x) : Nonempty (TimeOrientation (metric h)) := by
  classical
  let t : (⨆ i, O i : Opens V) → Set V := fun x ↦ {v | ∀ i, ∀ hx : x.1 ∈ O i, (σ i).IsFutureTimelike (x := ⟨x, hx⟩) v}
  have hconv : ∀ x, Convex ℝ (t x) := fun x v hv w hw a b ha hb hab i hx ↦
    (σ i).convex_isFutureTimelike ⟨x, hx⟩ (hv i hx) (hw i hx) ha hb hab
  obtain ⟨X, hX⟩ := exists_continuous_forall_mem_convex_of_local hconv (by
    rintro ⟨x, hx⟩
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
    refine ⟨Subtype.val ⁻¹' (O i : Set V), ((O i).isOpen.preimage continuous_subtype_val).mem_nhds hi,
      fun y ↦ if hy : y.1 ∈ O i then ((σ i).field ⟨y, hy⟩ : V) else 0, ?_, fun y hy j hj ↦ ?_⟩
    · rw [continuousOn_iff_continuous_restrict]
      refine ((σ i).continuous_field_opens_model.comp (f := fun y : (Subtype.val ⁻¹' (O i : Set V) : Set (⨆ i, O i : Opens V)) ↦
        (⟨y.1.1, y.2⟩ : O i)) (by fun_prop)).congr fun y ↦ ?_
      exact (dif_pos (c := y.1.1 ∈ O i) (t := fun hy ↦ ((σ i).field ⟨y.1.1, hy⟩ : V)) (e := fun _ ↦ 0) y.2).symm
    · have hy' : y.1 ∈ O i := hy
      simp only [dif_pos hy']
      exact ((ho i j _ ⟨hy', hj⟩).isFutureTimelike_iff hy' hj _).1 ((σ i).isFutureTimelike_field _))
  exact ⟨.ofField X X.continuous fun x ↦ by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 x.2
    exact (hX x i hi).1⟩

namespace WaveData

variable {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w}
  [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] {D : WaveData g K Sig}
  {u u₁ u₂ : V → ℝ} {U U₁ U₂ : Opens V}

variable (F) in
/-- **The unique maximal GHD** (Theorem 4.77): a GHD that contains every GHD of the data and is equal to it on its domain. -/
def IsUMGHD (D : WaveData g K Sig) (U : Opens V) (u : V → ℝ) : Prop :=
  D.IsGHD F U u ∧ ∀ (U' : Opens V) (u' : V → ℝ), D.IsGHD F U' u' → U' ≤ U ∧ EqOn u u' U'

omit [FiniteDimensional ℝ V] in
/-- Two have the same domain and are equal on it. -/
theorem IsUMGHD.unique (h₁ : D.IsUMGHD F U₁ u₁) (h₂ : D.IsUMGHD F U₂ u₂) : U₁ = U₂ ∧ EqOn u₁ u₂ U₁ :=
  have e := le_antisymm (h₂.2 _ _ h₁.1).1 (h₁.2 _ _ h₂.1).1
  ⟨e, e ▸ (h₁.2 _ _ h₂.1).2⟩

variable (hg : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2))
include hg

/-- **A union of GHDs `(O i, u)` of the same data, `S` connected, is a GHD if the intersections `O i ∩ O j` are.** -/
theorem IsGHD.iSup_of_inf [ConnectedSpace Sig] {ι : Type*} [Nonempty ι] {O : ι → Opens V} (h : ∀ i, D.IsGHD F (O i) u)
    (h' : ∀ i j, D.IsGHD F (O i ⊓ O j) u) : D.IsGHD F (⨆ i, O i) u := by
  haveI := FiniteDimensional.proper ℝ V
  have hsol : D.Solves F (⨆ i, O i) u := by
    have := D.solves_solutionsGlue (F := F) (range O) u (range_nonempty O) (by rintro _ ⟨i, rfl⟩; exact (h i).1)
    rwa [sSup_range] at this
  have k : IsHyperbolicOn g u (⨆ i, O i) := hsol.1.isHyperbolicOn hg.continuous
  have hconn : ∀ i j, IsPreconnected ((O i ⊓ O j : Opens V) : Set V) := fun i j ↦ (h' i j).isPreconnected_domain hg
  -- the time orientations, reversed if necessary, agree with one of them
  have hk : ∀ i, IsHyperbolicOn g u (O i) := fun i ↦ (h i).1.1.isHyperbolicOn hg.continuous
  have hσ : ∀ i, Nonempty (TimeOrientation (metric (hk i))) := fun i ↦ by obtain ⟨-, -, _, σ, -⟩ := h i; exact ⟨σ⟩
  let i₀ : ι := Classical.arbitrary ι
  let σ₀ := (hσ i₀).some
  have H : ∀ i, ∃ τ : TimeOrientation (metric (hk i)), σ₀.SameFutureOn τ (O i₀ ⊓ O i : Opens V) := fun i ↦
    (TimeOrientation.sameFutureOn_or_reverse (σ₁ := σ₀) (σ₂ := (hσ i).some) (hconn i₀ i) subset_rfl le_rfl
      (agreeOn_metric fun _ _ ↦ rfl)).elim (fun H ↦ ⟨_, H⟩) fun H ↦ ⟨_, H⟩
  choose τ hτ using H
  -- they agree at a point of `S`, hence on the connected intersections
  obtain ⟨p⟩ := (inferInstance : Nonempty Sig)
  have hp : ∀ i, D.emb p ∈ O i := fun i ↦ (h i).2.1 ⟨p, rfl⟩
  have hso : ∀ i, SameOrientationAt σ₀ (τ i) (D.emb p) := fun i ↦
    (sameOrientationAt_iff_sameFutureOn σ₀ (τ i) (hp i₀) (hp i) rfl).2 fun y a b hy ↦ hτ i y a b (hy ▸ ⟨hp i₀, hp i⟩)
  have hagree : ∀ i j, ∀ x ∈ O i ⊓ O j, SameOrientationAt (τ i) (τ j) x := fun i j ↦ by
    have hS : SameOrientationAt (τ i) (τ j) (D.emb p) := by
      obtain ⟨a, b, n, hn, hn'⟩ := hso i
      exact ⟨hp i, hp j, n, hn', ((hso j).isFutureTimelike_iff a (hp j) n).1 hn⟩
    rcases TimeOrientation.sameFutureOn_or_reverse (σ₁ := τ i) (σ₂ := τ j) (hconn i j) subset_rfl le_rfl (agreeOn_metric fun _ _ ↦ rfl) with H | H
    · exact fun x hx ↦ (sameOrientationAt_iff_sameFutureOn (τ i) (τ j) hx.1 hx.2 rfl).2 fun y a b hy ↦ H y a b (hy ▸ hx)
    · exfalso
      have h1 : SameOrientationAt (τ i) (τ j).reverse (D.emb p) :=
        (sameOrientationAt_iff_sameFutureOn (τ i) (τ j).reverse (hp i) (hp j) rfl).2 fun y a b hy ↦ H y a b (hy ▸ ⟨hp i, hp j⟩)
      obtain ⟨a, b, n, hn, hn'⟩ := hS
      have h2 := (h1.isFutureTimelike_iff a b n).1 hn
      have h3 : field g u (D.emb p) ((τ j).field ⟨_, b⟩ : V) n < 0 := hn'.2
      have h4 : field g u (D.emb p) (-((τ j).field ⟨_, b⟩ : V)) n < 0 := h2.2
      have h5 : ∀ (B : V →L[ℝ] V →L[ℝ] ℝ) (a b : V), B (-a) b = -B a b := fun B a b ↦ by simp
      have h6 := (h5 _ _ _).symm.trans_lt h4
      linarith
  obtain ⟨ρ⟩ := nonempty_timeOrientation_iSup k τ hagree
  have hlip := (metric_isCkMetric k hg (hsol.1.contDiffOn.of_le (by rfl))).isLocallyLipschitz_of_one_le
    (show ((1 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
  have A := fun i ↦ (h i).ambient hg ρ (le_iSup O i)
  obtain ⟨-, c, d⟩ := Causal.Causality.globallyHyperbolicOn_iSup O (ρ.ambientCausality_absolutelyMinimalOn _) (fun i ↦ (A i).1)
    (fun _ ↦ ρ.ambientCausality_causallyArcConnectedOn _) (fun _ ↦ ρ.ambientCausality_pushUpOn hlip _)
    (fun i O' hO' ↦ ρ.ambientCausality_chronalNeighboursOn O' (hO'.trans (le_iSup O i))) (fun i ↦ (A i).2)
    fun i j ↦ ((h' i j).ambient hg ρ (inf_le_left.trans (le_iSup O i))).2
  exact isGHD_of_isCauchySurfaceOn hg ρ hsol le_rfl ((h i₀).2.1.trans (le_iSup O i₀)) d c

/-- Two GHDs contained in a third, of the same function: their intersection is a GHD. -/
theorem IsGHD.inf_of_le [PreconnectedSpace Sig] (h : D.IsGHD F U u) (h₁ : D.IsGHD F U₁ u) (h₂ : D.IsGHD F U₂ u) (h₁U : U₁ ≤ U) (h₂U : U₂ ≤ U) :
    D.IsGHD F (U₁ ⊓ U₂) u := by
  haveI := FiniteDimensional.proper ℝ V
  obtain ⟨-, -, k, σ, -, -⟩ := id h
  obtain ⟨a, b⟩ := h.ambient hg σ le_rfl
  have hC := σ.ambientCausality_causallyArcConnectedOn U
  have c₁ := Causal.Causality.causallyConvexIn_of_isCauchySurfaceOn_of_secondCountable a.1 hC h₁U h₁.2.1 (h₁.ambient hg σ h₁U).2 b
  have c₂ := Causal.Causality.causallyConvexIn_of_isCauchySurfaceOn_of_secondCountable a.1 hC h₂U h₂.2.1 (h₂.ambient hg σ h₂U).2 b
  have c : σ.ambientCausality.CausallyConvexIn ((U₁ ⊓ U₂ : Opens V) : Set V) U :=
    ⟨inter_subset_left.trans h₁U, fun p hp q hq z hz ↦ ⟨c₁.2 p hp.1 q hq.1 hz, c₂.2 p hp.2 q hq.2 hz⟩⟩
  have hS : D.surface ⊆ (U₁ ⊓ U₂ : Opens V) := fun x hx ↦ ⟨h₁.2.1 hx, h₂.2.1 hx⟩
  exact isGHD_of_isCauchySurfaceOn hg σ h.1 (inf_le_left.trans h₁U) hS (.of_causallyConvexIn hC a c) (b.of_causallyConvexIn c hS)

variable (hF : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ F p.1 p.2)) [ConnectedSpace Sig]
include hF

/-- **Remark 4.78, the form proved**: if a GHD exists and the domains of any two GHDs have a connected intersection, there is a unique maximal GHD. -/
theorem exists_isUMGHD (hex : ∃ U u, D.IsGHD F U u)
    (hconn : ∀ U₁ u₁ U₂ u₂, D.IsGHD F U₁ u₁ → D.IsGHD F U₂ u₂ → IsPreconnected ((U₁ ⊓ U₂ : Opens V) : Set V)) : ∃ U u, D.IsUMGHD F U u := by
  classical
  obtain ⟨U₀, u₀, h₀⟩ := hex
  let 𝒰 : Set (Opens V × (V → ℝ)) := {p | D.IsGHD F p.1 p.2}
  haveI : Nonempty 𝒰 := ⟨⟨(U₀, u₀), h₀⟩⟩
  have agree : ∀ p ∈ 𝒰, ∀ q ∈ 𝒰, EqOn p.2 q.2 (p.1 ⊓ q.1 : Opens V) := fun p hp q hq ↦ ers_theorem_4_64 hg hF hp hq (hconn _ _ _ _ hp hq)
  let v : V → ℝ := fun x ↦ if hx : ∃ p ∈ 𝒰, x ∈ p.1 then hx.choose.2 x else 0
  have hv : ∀ p ∈ 𝒰, EqOn p.2 v p.1 := fun p hp x hx ↦ by
    have hx' : ∃ p ∈ 𝒰, x ∈ p.1 := ⟨p, hp, hx⟩
    simp only [v, dif_pos hx']
    exact agree p hp _ hx'.choose_spec.1 ⟨hx, hx'.choose_spec.2⟩
  refine ⟨⨆ p : 𝒰, p.1.1, v, IsGHD.iSup_of_inf hg (fun p ↦ p.2.congr (hv _ p.2)) fun p q ↦ ?_,
    fun U' u' h' ↦ ⟨le_iSup (fun p : 𝒰 ↦ p.1.1) ⟨(U', u'), h'⟩, (hv (U', u') h').symm⟩⟩
  obtain ⟨w, hw, -, hw₁, -⟩ := (ers_remark_4_67 hg hF p.2 q.2 (hconn _ _ _ _ p.2 q.2)).1.1
  exact hw.congr fun x hx ↦ (hw₁ hx).trans (hv _ p.2 hx.1)

/-- **A unique maximal GHD exists if and only if a GHD exists and the domains of any two GHDs have a connected intersection**, for any equation, `S` connected. -/
theorem exists_isUMGHD_iff : (∃ U u, D.IsUMGHD F U u) ↔ (∃ U u, D.IsGHD F U u) ∧
    ∀ U₁ u₁ U₂ u₂, D.IsGHD F U₁ u₁ → D.IsGHD F U₂ u₂ → IsPreconnected ((U₁ ⊓ U₂ : Opens V) : Set V) := by
  refine ⟨fun ⟨U, u, h⟩ ↦ ⟨⟨U, u, h.1⟩, fun U₁ u₁ U₂ u₂ h₁ h₂ ↦ ?_⟩, fun h ↦ exists_isUMGHD hg hF h.1 h.2⟩
  obtain ⟨a₁, b₁⟩ := h.2 _ _ h₁
  obtain ⟨a₂, b₂⟩ := h.2 _ _ h₂
  exact (h.1.inf_of_le hg (h₁.congr b₁.symm) (h₂.congr b₂.symm) a₁ a₂).isPreconnected_domain hg

/-- **The meanings of « maximal » agree**, when any two GHDs have domains with a connected intersection: a GHD extends every GHD (Theorem 4.77); or no GHD has a strictly larger
domain (`:1094`); or no GHD has a strictly larger domain and is equal to it on its domain (`:117`). -/
theorem isUMGHD_tfae (hconn : ∀ U₁ u₁ U₂ u₂, D.IsGHD F U₁ u₁ → D.IsGHD F U₂ u₂ → IsPreconnected ((U₁ ⊓ U₂ : Opens V) : Set V)) (h : D.IsGHD F U u) :
    List.TFAE [D.IsUMGHD F U u, ∀ U' u', D.IsGHD F U' u' → ¬ U < U', ∀ U' u', D.IsGHD F U' u' → U < U' → ¬ EqOn u u' U] := by
  tfae_have 1 → 2 := fun H U' u' h' hlt ↦ absurd (H.2 U' u' h').1 (not_le_of_gt hlt)
  tfae_have 2 → 3 := fun H U' u' h' hlt ↦ absurd hlt (H U' u' h')
  tfae_have 3 → 1 := fun H ↦ by
    obtain ⟨W, w, hW⟩ := exists_isUMGHD hg hF ⟨U, u, h⟩ hconn
    obtain ⟨hle, heq⟩ := hW.2 U u h
    rcases hle.eq_or_lt with rfl | hlt
    · exact ⟨h, fun U' u' h' ↦ ⟨(hW.2 U' u' h').1, fun x hx ↦ (heq ((hW.2 U' u' h').1 hx)).symm.trans ((hW.2 U' u' h').2 hx)⟩⟩
    · exact absurd heq.symm (H W w hW.1 hlt)
  tfae_finish

section Field

variable {T : V → V} (hT : ContDiff ℝ 1 T) (hgT : IsTimelikeField g T)
  (honce : ∀ I γ, IsMaximalIntegralCurve T I γ → (γ '' I ∩ D.surface).Subsingleton)
include hT hgT honce

omit hF in
/-- Lemma 4.70 for two GHDs: under (4.62) the intersection of the domains is connected. -/
theorem isPreconnected_inf_of_isTimelikeField (h₁ : D.IsGHD F U₁ u₁) (h₂ : D.IsGHD F U₂ u₂) : IsPreconnected ((U₁ ⊓ U₂ : Opens V) : Set V) := by
  haveI := FiniteDimensional.proper ℝ V
  obtain ⟨-, -, _, σ₁, -, -⟩ := id h₁
  obtain ⟨-, -, _, σ₂, -, -⟩ := id h₂
  exact (ers_lemma_4_70 σ₁ σ₂ hT hgT ⟨range_nonempty _, D.isPreconnected_surface⟩ h₁.2.1 h₂.2.1 (h₁.ambient hg σ₁ le_rfl).2
    (h₂.ambient hg σ₂ le_rfl).2 honce).isPreconnected

/-- **ERS Theorem 4.77 for data that have a GHD** (`hex`, the conclusion of Theorem 4.75 for `D`): there is a unique maximal GHD; two have the same domain and are equal on it. -/
theorem ers_theorem_4_77_of_exists (hex : ∃ U u, D.IsGHD F U u) : (∃ U u, D.IsUMGHD F U u) ∧
    ∀ U u U' u', D.IsUMGHD F U u → D.IsUMGHD F U' u' → U = U' ∧ EqOn u u' U :=
  ⟨exists_isUMGHD hg hF hex fun _ _ _ _ ↦ isPreconnected_inf_of_isTimelikeField hg hT hgT honce, fun _ _ _ _ h h' ↦ h.unique h'⟩

/-- **ERS Theorem 4.77** (`ghd_02_19.tex:1031`) with the cited local existence (`:1012`) as its one hypothesis that is not printed. -/
theorem ers_theorem_4_77_of_localExistence (hex : LocalExistence.{u, v, w} g F) : (∃ U u, D.IsUMGHD F U u) ∧
    ∀ U u U' u', D.IsUMGHD F U u → D.IsUMGHD F U' u' → U = U' ∧ EqOn u u' U :=
  ers_theorem_4_77_of_exists hg hF hT hgT honce (exists_isGHD_of_isTimelikeField hg hF hT.continuous hgT (hex K Sig D))

end Field

end WaveData

/-! ### Superluminal equations -/

section Superluminal

variable {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- **Superluminal** (`ghd_02_19.tex:102`): whenever `g` is Lorentzian, every vector that is causal for the Minkowski metric is causal for `g`. -/
def IsSuperluminal (g : ℝ → ((ℝ × X) →L[ℝ] ℝ) → (ℝ × X) →L[ℝ] (ℝ × X) →L[ℝ] ℝ) : Prop :=
  ∀ a p, IsLorentzForm (g a p) → ∀ v : ℝ × X, v ≠ 0 → minkowskiForm X v v ≤ 0 → g a p v v ≤ 0

/-- « In particular superluminal equations have this property » (`:828`): `∂₀` is timelike for all `u`, `du`. -/
theorem IsSuperluminal.isTimelikeField {g : ℝ → ((ℝ × X) →L[ℝ] ℝ) → (ℝ × X) →L[ℝ] (ℝ × X) →L[ℝ] ℝ} (h : IsSuperluminal g) :
    IsTimelikeField g fun _ ↦ (1, 0) := by
  intro a p hB _
  set B := g a p
  have h0 : B (1, 0) (1, 0) ≤ 0 := h a p hB _ (by simp) (by simp)
  refine lt_of_le_of_ne h0 fun h1 ↦ ?_
  -- a null `∂₀` interior to the cone is orthogonal to everything
  have h2 : ∀ w : ℝ × X, B (1, 0) w = 0 := fun w ↦ by
    have hev : ∀ᶠ s : ℝ in 𝓝 0, minkowskiForm X ((1, 0) + s • w) ((1, 0) + s • w) < 0 :=
      (show Continuous fun s : ℝ ↦ minkowskiForm X ((1, 0) + s • w) ((1, 0) + s • w) by fun_prop).continuousAt.eventually_lt continuousAt_const (by simp)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    have h3 : ∀ s ∈ Metric.ball (0 : ℝ) ε, 2 * s * B (1, 0) w + s ^ 2 * B w w ≤ 0 := fun s hs ↦ by
      have h4 := hball s hs
      have h5 := h a p hB _ (fun h ↦ by rw [h] at h4; simp at h4) h4.le
      have e : B ((1, 0) + s • w) ((1, 0) + s • w) = B (1, 0) (1, 0) + 2 * s * B (1, 0) w + s ^ 2 * B w w := by
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hB.symm w (1, 0)]; ring
      change B _ _ ≤ 0 at h5
      rw [e, h1] at h5; linarith
    by_contra hne
    let M := |B w w| + 1
    have hM : 0 < M := by positivity
    have hb : 0 < |B (1, 0) w| := abs_pos.2 hne
    let r := min (ε / 2) (|B (1, 0) w| / M)
    have hr : 0 < r := lt_min (half_pos hε) (div_pos hb hM)
    have hrε : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hrM : r * M ≤ |B (1, 0) w| := (le_div_iff₀ hM).1 (min_le_right _ _)
    have h6 : -(|B w w|) ≤ B w w := neg_abs_le _
    rcases lt_or_gt_of_ne hne with hn | hn
    · have h7 := h3 (-r) (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hr]; exact hrε)
      rw [abs_of_neg hn] at hrM hb
      simp only [M] at hrM
      nlinarith [mul_pos hr hb, mul_pos hr hr, mul_le_mul_of_nonneg_left hrM hr.le, mul_le_mul_of_nonneg_left h6 (sq_nonneg r)]
    · have h7 := h3 r (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr]; exact hrε)
      rw [abs_of_pos hn] at hrM hb
      simp only [M] at hrM
      nlinarith [mul_pos hr hb, mul_pos hr hr, mul_le_mul_of_nonneg_left hrM hr.le, mul_le_mul_of_nonneg_left h6 (sq_nonneg r)]
  obtain ⟨t, ht, -⟩ := hB.signature
  have ht0 : t ≠ 0 := fun h ↦ by rw [h] at ht; simp at ht
  have h3 := hB.pos_of_orthogonal ht (by rw [hB.symm]; exact h2 t) (show ((1, 0) : ℝ × X) ≠ 0 by simp)
  exact absurd h1 h3.ne'

/-- **Theorem 4.77 for a superluminal equation** with data on a connected `S` met at most once by each line parallel to `∂₀`, from the cited local existence. -/
theorem WaveData.ers_theorem_4_77_superluminal [FiniteDimensional ℝ X] {g : ℝ → ((ℝ × X) →L[ℝ] ℝ) → (ℝ × X) →L[ℝ] (ℝ × X) →L[ℝ] ℝ}
    {F : ℝ → ((ℝ × X) →L[ℝ] ℝ) → ℝ} {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w} [TopologicalSpace Sig] [ChartedSpace K Sig]
    [IsManifold 𝓘(ℝ, K) ∞ Sig] [ConnectedSpace Sig] {D : WaveData g K Sig} (hg : ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × X) →L[ℝ] ℝ) ↦ g p.1 p.2))
    (hF : ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × X) →L[ℝ] ℝ) ↦ F p.1 p.2)) (hsup : IsSuperluminal g) (honce : InjOn Prod.snd D.surface)
    (hex : LocalExistence.{u, v, w} g F) : ∃ U u, D.IsUMGHD F U u := by
  refine (ers_theorem_4_77_of_localExistence hg hF contDiff_const hsup.isTimelikeField (fun I γ hγ ↦ ?_) hex).1
  -- the integral curves of `∂₀` are vertical
  rintro _ ⟨⟨s, hs, rfl⟩, hsS⟩ _ ⟨⟨t, ht, rfl⟩, htS⟩
  have h1 : ∀ r ∈ I, HasDerivWithinAt (fun r ↦ (γ r).2) (0 : X) I r := fun r hr ↦
    ((ContinuousLinearMap.snd ℝ ℝ X).hasFDerivAt.comp_hasDerivWithinAt r (hγ.isIntegralCurveOn r hr) :)
  have h2 := hγ.ordConnected.convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) h1 (fun _ _ ↦ by simp) ht hs
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h2
  exact honce hsS htS h2

end Superluminal

end Lorentz.Quasilinear
