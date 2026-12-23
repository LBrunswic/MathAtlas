import Lorentz.HypersurfaceDevelopment.Theorems
import Lorentz.SubluminalUniqueness
import Lorentz.QuasilinearEquation.Examples

/-!
# ERS, Theorems 4.79 and 4.80, for data that have a globally hyperbolic development

Programme target T-loc-quasilinear-mughd (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked**: `ersthm:ThmMUGHD` and
`ersthm:consider_subluminal_quasilinear_wave` wait on OQ-188.
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, `:1053–1075`.

> Consider a subluminal quasilinear wave equation of the form \eqref{QuasilinearEq}. Given initial data on a connected hypersurface $S$ that is
> acausal with respect to the Minkowski metric there exists a UGHD $u : U \to \R$ with the property that the domain of any other UGHD is
> contained in $U$. The UGHD $u : U \to \R$ is called the \emph{maximal unique globally hyperbolic development} (MUGHD). (Theorem 4.79)

> Consider a subluminal quasilinear wave equation of the form \eqref{QuasilinearEq}. Given initial data on a connected hypersurface $S$ that is
> acausal with respect to the Minkowski metric there exists a unique $m$-MGHD, i.e., a $m$-GHD $u_{\max}: U_{\max} \to \R$  with the property that
> for any other $m$-GHD $u: U \to \R$ of the same initial data we have $U \subseteq U_{\max}$ and $u_{\max}|_U = u$. (Theorem 4.80)

* `WaveData.IsGHD.exists_isMGHD_le`: every GHD contains an m-GHD (`:1061`).
* `WaveData.IsGHD.iSup`, `WaveData.IsMGHD.iSup`: the union of GHDs, or of m-GHDs, of one function is one, `S` being acausal for `m`.
* `WaveData.ers_theorem_4_79_of_exists`, `WaveData.ers_theorem_4_80_of_exists`: the two theorems, with uniqueness. One hypothesis is not in the print, `hex`: the
  data `D` have a GHD. `WaveData.exists_isMUGHD_iff`: it is necessary, a MUGHD being a GHD.
* `WaveData.isMaximalMGHD_tfae`: for an m-GHD, « contains every other m-GHD » (4.80), « is contained strictly in no m-GHD » (`:1094`) and « is not extendible
  as an m-GHD » (`:117`) are equivalent. So « m-MGHD » has one meaning.
* `WaveData.IsMaximalMGHD.le_of_isMUGHD`: the m-MGHD is contained in the MUGHD, and they are equal there (`:1075`).
* `exData_isMUGHD_top`: an instance with no hypothesis left, computed.

## The hypothesis `hex`

It is the conclusion of Theorem 4.75 (`:1001`) for the one data `D`; nothing is asked of other data. The paper uses 4.75 in the same place (`:1061`). It is
not itself what the paper takes from the literature, except for data on `{t = 0}` (`:1007`, without a reference): for a general `S` that is local existence, a GHD of the
data on a small piece of `S` (`:1012`, Sogge), from which 4.75 is proved by patching. The patching is not here (target T-loc-quasilinear-existence).

## Hypothesis checklist

| paper | here |
|---|---|
| `g` smooth, Lorentz metric valued (`:812`) | ✓ smooth in all its arguments, covariant components; ⚠ weakened: Lorentzian along the solutions only |
| subluminal (`:102`, `:973`) | ✓ `IsSubluminal g` |
| `F` smooth, `F(0, 0) = 0` | ✓ smooth; `F(0, 0) = 0` ⚠ not asked |
| `S` a connected hypersurface | ✓ embedded, without boundary, `[ConnectedSpace Sig]` |
| initial data on `S` (`:814`) | ✓ `WaveData` |
| `S` acausal for `m` | ✓ in the whole of `ℝ × X` |
| a GHD (`:814`), an m-GHD (`:974`), a UGHD (`:1053`) | ✓ `IsGHD`, `IsMGHD`, `IsUGHD`; « Cauchy hypersurface »: met in exactly one point by every inextendible timelike curve, piecewise smooth |
| the domains connected (`:100`; not asked at `:814`) | ✓ a consequence: `IsGHD.isPreconnected_domain` (`Lorentz.GluedRestart.Extension`), `S` being connected |
| a GHD exists (Theorem 4.75) | ⚠ named: `hex`, for `D` only |

## SCOPE (disclosed)

* Local existence for (4.61) is not proved, nor stated.
* No other fact is cited. O'Neill 14.38 and 14.43 (`:1061`) are replaced by `WaveData.exists_isDevelopmentIn`. That any open set with a Cauchy surface is globally
  hyperbolic (Geroch) is not used: the domains met are causally convex in a globally hyperbolic one, or unions of such.
* That overlaps of UGHDs are connected, and Remark 4.67, are not used: each domain is causally convex in the union, `S` being acausal in it.
* « In general the latter is strictly bigger » (`:1075`) is not proved. In the instance the two are equal.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.Quasilinear.WaveData

universe u v w

variable {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {g : ℝ → ((ℝ × X) →L[ℝ] ℝ) → (ℝ × X) →L[ℝ] (ℝ × X) →L[ℝ] ℝ} {F : ℝ → ((ℝ × X) →L[ℝ] ℝ) → ℝ}
  {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w}
  [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] {D : WaveData g K Sig}
  {u₁ : ℝ × X → ℝ} {U : Opens (ℝ × X)}
  (hsub : IsSubluminal g) (hg : ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × X) →L[ℝ] ℝ) ↦ g p.1 p.2))
  (hac : (minkowskiTime X).causality.IsAcausal D.surface)
include hsub hg hac

omit [FiniteDimensional ℝ X] hg in
/-- For a time orientation of `g(u, du)` on `W` that points to increasing `x⁰`: `≤_W` is antisymmetric and `S` is acausal in `W`. -/
private theorem forward_facts {W : Opens (ℝ × X)} {k : IsHyperbolicOn g u₁ W} {ρ : TimeOrientation (metric k)}
    (hρ : ∀ x : W, 0 < (ρ.field x : ℝ × X).1) :
    (∀ ⦃x y⦄, ρ.ambientCausality.le W x y → ρ.ambientCausality.le W y x → x = y) ∧ ρ.ambientCausality.IsAcausalOn W D.surface := by
  have hn := (nested_minkowski (hsub.isSubluminalOn k) hρ).1
  exact ⟨fun x y h h' ↦ minkowskiTime_isCausal X ((minkowskiTime X).causality.le_mono le_top (hn h))
      ((minkowskiTime X).causality.le_mono le_top (hn h')),
    fun x hx y hy h ↦ hac x hx y hy ((minkowskiTime X).causality.le_mono le_top (hn h))⟩

/-- **An m-GHD inside every GHD** (`ghd_02_19.tex:1061`): the domain contains an open `W ⊇ S` on which `u₁` is an m-GHD. -/
theorem IsGHD.exists_isMGHD_le [PreconnectedSpace Sig] (h : D.IsGHD F U u₁) : ∃ W ≤ U, D.IsMGHD F W u₁ := by
  haveI := FiniteDimensional.proper ℝ X
  obtain ⟨W, hW⟩ := D.exists_isDevelopmentIn hac h.2.1
  obtain ⟨k, σ, hσ, -⟩ := h.exists_forward hsub hg
  obtain ⟨hanti, hS⟩ := forward_facts hsub hac hσ
  -- `S` is a Cauchy surface of `W` for `g(u₁, du₁)`
  obtain ⟨a, b⟩ := h.ambient hg σ le_rfl
  have h2 : ∀ n : ℕ, (n : ℕ∞ω) ≤ ∞ := fun n ↦ by exact_mod_cast le_top
  have k' : IsHyperbolicOn g u₁ W := ⟨fun x hx ↦ k.lorentz x (hW.le hx), k.continuousOn.mono hW.le⟩
  let τ : TimeOrientation (metric k') := σ.restrictOfLE hW.le
  have hin := inextensibleNestedOn_minkowski (hsub.isSubluminalOn k') (hg.of_le (h2 2)) ((h.1.1.contDiffOn.mono hW.le).of_le (h2 3))
    (σ := τ) fun x ↦ hσ ⟨x, hW.le x.2⟩
  have c := (σ.restrictOfLE_isCauchySurfaceOn_iff hW.le le_rfl).1 (Causal.Causality.IsCauchySurfaceOn.of_nested hin hW.isCauchySurfaceOn)
  have hconv := Causal.Causality.causallyConvexIn_of_isAcausalOn_of_secondCountable hanti
    (σ.ambientCausality_causallyArcConnectedOn U) hW.le hW.subset c hS
  exact ⟨W, hW.le, isGHD_of_isCauchySurfaceOn hg σ h.1 hW.le hW.subset
    (.of_causallyConvexIn (σ.ambientCausality_causallyArcConnectedOn U) a hconv) c, hW.globallyHyperbolicOn,
    hW.isTimelikeCauchyOn ∞ (by simp)⟩

/-- **The union of GHDs of one function is a GHD**, for a subluminal equation and `S` acausal for `m`. -/
theorem IsGHD.iSup [PreconnectedSpace Sig] {ι : Type*} [Nonempty ι] {O : ι → Opens (ℝ × X)} (h : ∀ i, D.IsGHD F (O i) u₁) :
    D.IsGHD F (⨆ i, O i) u₁ := by
  haveI := FiniteDimensional.proper ℝ X
  have hsol : D.Solves F (⨆ i, O i) u₁ := by
    have := D.solves_solutionsGlue (F := F) (range O) u₁ (range_nonempty O) (by rintro _ ⟨i, rfl⟩; exact (h i).1)
    rwa [sSup_range] at this
  have k : IsHyperbolicOn g u₁ (⨆ i, O i) := hsol.1.isHyperbolicOn hg.continuous
  obtain ⟨ρ, hρ, -⟩ := exists_timeOrientation k (hsub.isSubluminalOn k)
  obtain ⟨hanti, hS⟩ := forward_facts hsub hac hρ
  have H := fun i ↦ (h i).ambient hg ρ (le_iSup O i)
  have hconv : ∀ i, ρ.ambientCausality.CausallyConvexIn (O i : Set (ℝ × X)) (⨆ i, O i) := fun i ↦
    Causal.Causality.causallyConvexIn_of_isAcausalOn_of_secondCountable hanti (ρ.ambientCausality_causallyArcConnectedOn _)
      (le_iSup O i) (h i).2.1 (H i).2 hS
  have hlip := (metric_isCkMetric k hg (hsol.1.contDiffOn.of_le (by rfl))).isLocallyLipschitz_of_one_le
    (show ((1 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
  obtain ⟨-, c, d⟩ := Causal.Causality.globallyHyperbolicOn_iSup O (ρ.ambientCausality_absolutelyMinimalOn _) (fun i ↦ (H i).1)
    (fun _ ↦ ρ.ambientCausality_causallyArcConnectedOn _) (fun _ ↦ ρ.ambientCausality_pushUpOn hlip _)
    (fun i O' hO' ↦ ρ.ambientCausality_chronalNeighboursOn O' (hO'.trans (le_iSup O i))) (fun i ↦ (H i).2)
    fun i j ↦ (H i).2.of_causallyConvexIn (V := O i ⊓ O j)
      ⟨inf_le_left, fun p hp q hq z hz ↦
        ⟨(Causal.Causality.mem_diamond.1 hz).1 |> ρ.ambientCausality.le_mem_right,
          (hconv j).2 p hp.2 q hq.2 (Causal.Causality.mem_diamond.2
            ⟨ρ.ambientCausality.le_mono (le_iSup O i) (Causal.Causality.mem_diamond.1 hz).1,
              ρ.ambientCausality.le_mono (le_iSup O i) (Causal.Causality.mem_diamond.1 hz).2⟩)⟩⟩
      fun x hx ↦ ⟨(h i).2.1 hx, (h j).2.1 hx⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact isGHD_of_isCauchySurfaceOn hg ρ hsol le_rfl ((h i).2.1.trans (le_iSup O i)) d c

/-- The same for m-GHDs. -/
theorem IsMGHD.iSup [PreconnectedSpace Sig] {ι : Type*} [Nonempty ι] {O : ι → Opens (ℝ × X)} (h : ∀ i, D.IsMGHD F (O i) u₁) :
    D.IsMGHD F (⨆ i, O i) u₁ := by
  have h0 := IsGHD.iSup hsub hg hac fun i ↦ (h i).1
  have hC := Causal.Causality.isCauchySurfaceOn_iSup_of_isAcausalOn (C := (minkowskiTime X).causality) (U := O)
    (fun _ _ a b ↦ minkowskiTime_isCausal X ((minkowskiTime X).causality.le_mono le_top a) ((minkowskiTime X).causality.le_mono le_top b))
    (hac.isAcausalOn _) fun i ↦ (((D.isMGHD_iff hsub hg hac).1 (h i)).1).2
  have hD := Minkowski.IsDevelopmentIn.of_isCauchySurfaceOn hac le_rfl h0.2.1 hC
  exact ⟨h0, hD.globallyHyperbolicOn, hD.isTimelikeCauchyOn ∞ (by simp)⟩

omit hsub hg hac [FiniteDimensional ℝ X] [InnerProductSpace ℝ X] in
/-- One function equal to the members of a family of functions that agree on the overlaps. -/
private theorem exists_glue {𝒰 : Set (Opens (ℝ × X) × (ℝ × X → ℝ))}
    (h : ∀ p ∈ 𝒰, ∀ q ∈ 𝒰, EqOn p.2 q.2 (p.1 ⊓ q.1 : Opens (ℝ × X))) : ∃ v : ℝ × X → ℝ, ∀ p ∈ 𝒰, EqOn p.2 v p.1 := by
  classical
  refine ⟨fun x ↦ if hx : ∃ p ∈ 𝒰, x ∈ p.1 then hx.choose.2 x else 0, fun p hp x hx ↦ ?_⟩
  have hx' : ∃ p ∈ 𝒰, x ∈ p.1 := ⟨p, hp, hx⟩
  simp only [dif_pos hx']
  exact h p hp _ hx'.choose_spec.1 ⟨hx, hx'.choose_spec.2⟩

variable [ConnectedSpace Sig] (hF : ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × X) →L[ℝ] ℝ) ↦ F p.1 p.2))
include hF

/-- **ERS Theorem 4.79 for data that have a GHD** (`hex`, the conclusion of Theorem 4.75 for `D`): they have a MUGHD; two have the same domain and are equal on
it. -/
theorem ers_theorem_4_79_of_exists (hex : ∃ U u, D.IsGHD F U u) : (∃ U u, D.IsMUGHD F U u) ∧
    ∀ U u U' u', D.IsMUGHD F U u → D.IsMUGHD F U' u' → U = U' ∧ EqOn u u' U := by
  refine ⟨?_, fun _ _ _ _ h h' ↦ h.unique h'⟩
  obtain ⟨U₀, u₀, h₀⟩ := hex
  obtain ⟨W, -, hW⟩ := h₀.exists_isMGHD_le hsub hg hac
  have hA := hac.isAchronal (TimeOrientation.not_lt_self_of_isCausal (minkowskiTime_isCausal X))
  let 𝒰 : Set (Opens (ℝ × X) × (ℝ × X → ℝ)) := {p | D.IsUGHD F p.1 p.2}
  haveI : Nonempty 𝒰 := ⟨⟨(W, u₀), hW.isUGHD_of_isAchronal hg hF hsub hA⟩⟩
  obtain ⟨v, hv⟩ := exists_glue (𝒰 := 𝒰) fun p hp q hq ↦ hp.2 _ _ hq.1
  refine ⟨⨆ p : 𝒰, p.1.1, v, ⟨IsGHD.iSup hsub hg hac fun p ↦ p.2.1.congr (hv _ p.2), fun U' u' h' x hx ↦ ?_⟩,
    fun U' u' h' ↦ le_iSup (fun p : 𝒰 ↦ p.1.1) ⟨(U', u'), h'⟩⟩
  obtain ⟨p, hp⟩ := Opens.mem_iSup.1 hx.1
  exact (hv _ p.2 hp).symm.trans (p.2.2 _ _ h' ⟨hp, hx.2⟩)

/-- **ERS Theorem 4.80 for data that have a GHD**: they have an m-MGHD; two have the same domain and are equal on it. -/
theorem ers_theorem_4_80_of_exists (hex : ∃ U u, D.IsGHD F U u) : (∃ U u, D.IsMaximalMGHD F U u) ∧
    ∀ U u U' u', D.IsMaximalMGHD F U u → D.IsMaximalMGHD F U' u' → U = U' ∧ EqOn u u' U := by
  refine ⟨?_, fun _ _ _ _ h h' ↦ h.unique h'⟩
  obtain ⟨U₀, u₀, h₀⟩ := hex
  obtain ⟨W, -, hW⟩ := h₀.exists_isMGHD_le hsub hg hac
  have hA := hac.isAchronal (TimeOrientation.not_lt_self_of_isCausal (minkowskiTime_isCausal X))
  let 𝒰 : Set (Opens (ℝ × X) × (ℝ × X → ℝ)) := {p | D.IsMGHD F p.1 p.2}
  haveI : Nonempty 𝒰 := ⟨⟨(W, u₀), hW⟩⟩
  obtain ⟨v, hv⟩ := exists_glue (𝒰 := 𝒰) fun p hp q hq ↦ ers_corollary_4_73 hg hF hsub hA hp hq.1
  refine ⟨⨆ p : 𝒰, p.1.1, v, IsMGHD.iSup hsub hg hac fun p ↦ ⟨p.2.1.congr (hv _ p.2), p.2.2⟩, fun U' u' h' ↦
    ⟨le_iSup (fun p : 𝒰 ↦ p.1.1) ⟨(U', u'), h'⟩, (hv (U', u') h').symm⟩⟩

/-- **The hypothesis `hex` is necessary**: the data have a MUGHD if and only if they have a GHD. -/
theorem exists_isMUGHD_iff : (∃ U u, D.IsMUGHD F U u) ↔ ∃ U u, D.IsGHD F U u :=
  ⟨fun ⟨U, u, h⟩ ↦ ⟨U, u, h.1.1⟩, fun h ↦ (ers_theorem_4_79_of_exists hsub hg hac hF h).1⟩

/-- **The meanings of « m-MGHD » agree**: for an m-GHD `(U, u)`, it extends every m-GHD (Theorem 4.80); no m-GHD has a strictly larger domain (`:1094`); no m-GHD has a
strictly larger domain and is equal to `u` on `U` (`:117`). -/
theorem isMaximalMGHD_tfae {u : ℝ × X → ℝ} (h : D.IsMGHD F U u) : List.TFAE [D.IsMaximalMGHD F U u,
    ∀ U' u', D.IsMGHD F U' u' → ¬ U < U',
    ∀ U' u', D.IsMGHD F U' u' → U < U' → ¬ EqOn u u' U] := by
  tfae_have 1 → 2 := fun H U' u' h' hlt ↦ absurd (H.2 U' u' h').1 (not_le_of_gt hlt)
  tfae_have 2 → 3 := fun H U' u' h' hlt ↦ absurd hlt (H U' u' h')
  tfae_have 3 → 1 := fun H ↦ by
    obtain ⟨⟨V, v, hV⟩, -⟩ := ers_theorem_4_80_of_exists hsub hg hac hF ⟨U, u, h.1⟩
    obtain ⟨hle, heq⟩ := hV.2 U u h
    rcases hle.eq_or_lt with rfl | hlt
    · exact ⟨h, fun U' u' h' ↦ ⟨(hV.2 U' u' h').1, fun x hx ↦ (heq ((hV.2 U' u' h').1 hx)).symm.trans ((hV.2 U' u' h').2 hx)⟩⟩
    · exact absurd heq.symm (H V v hV.1 hlt)
  tfae_finish

/-- **An m-GHD is contained in the MUGHD, and they are equal there** (`:1075`). -/
theorem IsMGHD.le_of_isMUGHD {V : Opens (ℝ × X)} {u v : ℝ × X → ℝ} (h : D.IsMGHD F U u) (hV : D.IsMUGHD F V v) : U ≤ V ∧ EqOn u v U := by
  have hu := h.isUGHD_of_isAchronal hg hF hsub (hac.isAchronal (TimeOrientation.not_lt_self_of_isCausal (minkowskiTime_isCausal X)))
  have hle := hV.2 U u hu
  exact ⟨hle, fun x hx ↦ hu.2 V v hV.1.1 ⟨hx, hle hx⟩⟩

/-- **The m-MGHD is contained in the MUGHD, and they are equal there** (`:1075`). -/
theorem IsMaximalMGHD.le_of_isMUGHD {V : Opens (ℝ × X)} {u v : ℝ × X → ℝ} (h : D.IsMaximalMGHD F U u) (hV : D.IsMUGHD F V v) :
    U ≤ V ∧ EqOn u v U :=
  h.1.le_of_isMUGHD hsub hg hac hF hV

end Lorentz.Quasilinear.WaveData

namespace Lorentz.Quasilinear

variable (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

/-- `u = t` on the whole space is an m-GHD of the data `exData`: the union of the bands `{-(n+1) < t < n+1}`. -/
theorem exData_isMGHD_top : (exData X).IsMGHD (fun _ _ ↦ 0) ⊤ (exU X) := by
  have h := WaveData.IsMGHD.iSup (exG_isSubluminal X) (contDiff_exG X ∞) (exData_isAcausal X) (O := fun n : ℕ ↦ band X (-(n + 1 : ℝ)) (n + 1))
    fun n ↦ exData_isMGHD X (by have : (0 : ℝ) ≤ n := n.cast_nonneg
                                linarith) (by positivity)
  have e : (⨆ n : ℕ, band X (-(n + 1 : ℝ)) (n + 1)) = ⊤ := by
    refine top_unique fun z _ ↦ Opens.mem_iSup.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_gt |z.1|
    have := abs_lt.1 hn
    exact ⟨n, show -(n + 1 : ℝ) < z.1 by linarith, show z.1 < n + 1 by linarith⟩
  rwa [e] at h

/-- **An instance with no hypothesis left, computed**: `g(u, du) = -dt² + (1 + u² + (∂₀u)²) |dx|²`, `F = 0`, and the data of `u = t` on `{t = 0}`, in every dimension. The
MUGHD and the m-MGHD are both `u = t` on the whole space. The two existence theorems apply, `hex` being proved, and give the same by uniqueness. -/
theorem exData_isMUGHD_top : (exData X).IsMUGHD (fun _ _ ↦ 0) ⊤ (exU X) ∧ (exData X).IsMaximalMGHD (fun _ _ ↦ 0) ⊤ (exU X) ∧
    ∀ U u, ((exData X).IsMUGHD (fun _ _ ↦ 0) U u ∨ (exData X).IsMaximalMGHD (fun _ _ ↦ 0) U u) → U = ⊤ ∧ u = exU X := by
  have h := exData_isMGHD_top X
  have h1 : (exData X).IsMUGHD (fun _ _ ↦ 0) ⊤ (exU X) := ⟨h.isUGHD_of_isAchronal (contDiff_exG X ∞) contDiff_const (exG_isSubluminal X)
    ((exData_isAcausal X).isAchronal (TimeOrientation.not_lt_self_of_isCausal (minkowskiTime_isCausal X))), fun _ _ _ ↦ le_top⟩
  have h2 : (exData X).IsMaximalMGHD (fun _ _ ↦ 0) ⊤ (exU X) :=
    ((WaveData.isMaximalMGHD_tfae (exG_isSubluminal X) (contDiff_exG X ∞) (exData_isAcausal X) contDiff_const h).out 0 1).2
      fun _ _ _ ↦ not_top_lt
  refine ⟨h1, h2, fun U u H ↦ ?_⟩
  have key : ⊤ = U ∧ EqOn (exU X) u (⊤ : Opens (ℝ × X)) := H.elim (fun h' ↦ h1.unique h') fun h' ↦ h2.unique h'
  exact ⟨key.1.symm, funext fun x ↦ (key.2 (Opens.mem_top x)).symm⟩

/-- The two existence theorems applied to the instance. -/
theorem exData_exists_isMUGHD :
    (∃ U u, (exData X).IsMUGHD (fun _ _ ↦ 0) U u) ∧ ∃ U u, (exData X).IsMaximalMGHD (fun _ _ ↦ 0) U u := by
  have hex : ∃ U u, (exData X).IsGHD (fun _ _ ↦ 0) U u := ⟨_, _, exData_isGHD X (a := -1) (b := 1) (by norm_num) one_pos⟩
  exact ⟨(WaveData.ers_theorem_4_79_of_exists (exG_isSubluminal X) (contDiff_exG X ∞) (exData_isAcausal X) contDiff_const hex).1,
    (WaveData.ers_theorem_4_80_of_exists (exG_isSubluminal X) (contDiff_exG X ∞) (exData_isAcausal X) contDiff_const hex).1⟩

end Lorentz.Quasilinear
