import Lorentz.QuasilinearEquation.Family
import Causal.CExtConnexeSecondCountable

/-!
# ERS Theorems 4.79 and 4.80 for the solutions of the equation

Programme target T-loc-quasilinear-equation (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, `:814`, `:974`, `:1053–1074`.

> Given initial data on a connected hypersurface $S$ that is acausal with respect to the Minkowski metric there exists a UGHD
> $u : U \to \R$ with the property that the domain of any other UGHD is contained in $U$. (Theorem 4.79)

> Given initial data on a connected hypersurface $S$ that is acausal with respect to the Minkowski metric there exists a unique
> $m$-MGHD, i.e., a $m$-GHD $u_{\max}: U_{\max} \to \R$ with the property that for any other $m$-GHD $u: U \to \R$ of the same
> initial data we have $U \subseteq U_{\max}$ and $u_{\max}|_U = u$. (Theorem 4.80)

* `WaveData.IsMGHD`, `IsUGHD`, `IsMUGHD`, `IsMaximalMGHD`: the paper's notions, from `WaveData.IsGHD` of `Data`. `IsGHD.exists_forward`: for a
  subluminal `g` a GHD can be time-oriented to increasing `x⁰`. `isGHD_iff`, `isMGHD_iff`: in terms of
  `Causal.IsDevelopment`, `Causal.IsMDevelopment`.
* `WaveData.ers_theorem_4_79`, `ers_theorem_4_80`: from `Quasilinear.ers_theorem_4_79`, `_4_80` with `sol = D.Solves F` and
  `cau = waveCausality`. Discharged: `hcau`, `hfollow`, `hinext`, `hloc`, `hglue`, and « `u` solves on `W` » in `hDm`.
* `WaveData.ers_theorem_4_79_printed`, `ers_theorem_4_80_printed`: the same in the paper's notions; the conclusion then contains
  the global hyperbolicity.
* `Causal.Causality.causallyConvexIn_of_isAcausalOn_of_secondCountable`: an open set with a Cauchy surface that is acausal in a
  larger open set is causally convex in it. So the domain of an m-development is globally hyperbolic for Minkowski.

## Hypothesis checklist

| paper | here |
|---|---|
| `g` smooth, subluminal | ✓ carried; ⚠ weakened: Lorentzian along the solutions only |
| `F` smooth, `F(0, 0) = 0` | ⚠ not asked; the smoothness enters only through `hex`, `hlocal`, `hstep` |
| `S` connected, m-acausal | ✓ carried |
| a GHD (`:814`), an m-GHD (`:974`), a UGHD (`:1053`) | ✓ `IsGHD` (`Data`), `IsMGHD`, `IsUGHD` |
| Theorem 4.75: a GHD exists | ⚠ named: `hex` |
| O'Neill 14.38, 14.43: the domain of dependence of `S` in `U` for Minkowski (`:1061`) | ⚠ named: `hDm`; proved in `Lorentz.HypersurfaceDevelopment` (`WaveData.hDm_of_isAcausal`, `hDm_printed_of_isAcausal`) |
| an open set with a Cauchy surface is globally hyperbolic (`:1042`, implicit) | ⚠ named: `hG`. In `_printed` it is asked of all developments, in the other form of m-developments |
| Prop. 4.63; Theorem 4.64, Steps 2–5 | ⚠ named: `hlocal`, `hstay`, `hstep`, for each pair (m-GHD, GHD) |

## SCOPE (disclosed)

* Six named hypotheses remain, so neither theorem is the printed one; `hstay` is proved in `Frontier`, which leaves five. For `F` smooth each is a statement that the paper proves or
  cites. No instance with all six is given here in dimension `1 + d`, `d ≥ 1`. For the linear wave equation and `S` spacelike and
  acausal they hold together, by classical theorems not in Lean here: every development is an m-GHD, the overlap of two is one, and the
  solutions agree on it by uniqueness for the wave equation, so `O = U₁ ∩ U₂` serves in `hlocal` and in `hstep`.
* In `WaveData.ers_theorem_4_79` and `_4_80` « Cauchy surface » is ETT's, and the conclusion does not say that the domain is
  globally hyperbolic.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

/-- **An open set with a Cauchy surface `S`, `S` acausal in a larger open `B`, is causally convex in `B`**: `S` need not be
a Cauchy surface of `B`, as in `Causal.Causality.causallyConvexIn_of_isCauchySurfaceOn_of_secondCountable`. -/
theorem Causal.Causality.causallyConvexIn_of_isAcausalOn_of_secondCountable {M : Type*} [TopologicalSpace M]
    {C : Causal.Causality M} [T2Space M] [SecondCountableTopology M] {A B : Opens M}
    (hanti : ∀ ⦃x y : M⦄, C.le B x y → C.le B y x → x = y) (hC : C.CausallyArcConnectedOn B) (hAB : A ≤ B) {S : Set M}
    (hSA : S ⊆ A) (hA : C.IsCauchySurfaceOn A S) (hS : C.IsAcausalOn B S) : C.CausallyConvexIn (A : Set M) B := by
  have hext := Causal.Causality.curvesExtendOn_of_t1_secondCountable C B
  -- an inextensible curve of `B` through two related points
  have key : ∀ ⦃p q⦄, C.le B p q → p ≠ q → ∃ (I : Set ℝ) (c : ℝ → M), C.Inextensible B I c ∧
      ∃ s ∈ I, ∃ t ∈ I, s ≤ t ∧ c s = p ∧ c t = q := by
    intro p q hpq hne
    obtain ⟨γ, hγ, h0, h1⟩ := (hC B le_rfl p q).1.1 hpq
    obtain ⟨I, c, hc, hsub⟩ := hext γ 0 1 zero_le_one hγ
    obtain ⟨s, hs, hcs⟩ : γ 0 ∈ c '' I := hsub ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    obtain ⟨t, ht, hct⟩ : γ 1 ∈ c '' I := hsub ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    rw [h0] at hcs; rw [h1] at hct
    refine ⟨I, c, hc, s, hs, t, ht, le_of_not_gt fun h ↦ hne ?_, hcs, hct⟩
    have h' := hc.1.le_of_le ht hs h.le
    rw [hct, hcs] at h'
    exact hanti hpq h'
  refine ⟨hAB, fun p hp q hq r hr ↦ ?_⟩
  obtain ⟨hpr, hrq⟩ := Causal.Causality.mem_diamond.1 hr
  by_contra hrA
  obtain ⟨I₁, c₁, hc₁, s, hs, t, ht, hst, hcs, hct⟩ := key hpr fun h ↦ hrA (h ▸ hp)
  obtain ⟨τ₁, hτ₁, hτ₁S, h₁, -⟩ := Causal.Causality.exists_mem_cauchy_side hanti hAB hA hc₁ hs
    (by rw [hcs]; exact hp) (by rw [hct]; exact hrA)
  have a₁ : C.le B (c₁ τ₁) r := hct ▸ hc₁.1.le_of_le hτ₁ ht (h₁ hst).le
  obtain ⟨I₂, c₂, hc₂, s', hs', t', ht', hst', hcs', hct'⟩ := key hrq fun h ↦ hrA (h ▸ hq)
  obtain ⟨τ₂, hτ₂, hτ₂S, -, h₂⟩ := Causal.Causality.exists_mem_cauchy_side hanti hAB hA hc₂ ht'
    (by rw [hct']; exact hq) (by rw [hcs']; exact hrA)
  have a₂ : C.le B r (c₂ τ₂) := hcs' ▸ hc₂.1.le_of_le hs' hτ₂ (h₂ hst').le
  have heq := hS _ hτ₁S _ hτ₂S (C.le_trans a₁ a₂)
  rw [← heq] at a₂
  exact hrA (hanti a₂ a₁ ▸ hSA hτ₁S)

noncomputable section

namespace Lorentz

namespace Quasilinear

namespace WaveData

universe u v w

variable {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {g : ℝ → ((ℝ × X) →L[ℝ] ℝ) → (ℝ × X) →L[ℝ] (ℝ × X) →L[ℝ] ℝ} {F : ℝ → ((ℝ × X) →L[ℝ] ℝ) → ℝ}
  {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w}
  [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] (D : WaveData g K Sig)
  {u : ℝ × X → ℝ} {U : Opens (ℝ × X)}

/-! ### Developments, as printed -/

variable (F) in
/-- **An m-GHD** (`:974`): a GHD whose domain is globally hyperbolic for the Minkowski metric, with Cauchy hypersurface
`S`. -/
def IsMGHD (U : Opens (ℝ × X)) (u : ℝ × X → ℝ) : Prop :=
  D.IsGHD F U u ∧ (minkowskiTime X).causality.GloballyHyperbolicOn U ∧
    (minkowskiTime X).IsTimelikeCauchyOn ∞ U D.surface

variable (F) in
/-- **A unique GHD (UGHD)** (`:1053`): a GHD equal to every GHD on the intersection of the domains. -/
def IsUGHD (U : Opens (ℝ × X)) (u : ℝ × X → ℝ) : Prop :=
  D.IsGHD F U u ∧ ∀ (U' : Opens (ℝ × X)) (u' : ℝ × X → ℝ), D.IsGHD F U' u' → EqOn u u' (U ⊓ U' : Opens (ℝ × X))

variable (F) in
/-- **The MUGHD** (Theorem 4.79, `:1055`): a UGHD whose domain contains the domain of every UGHD. -/
def IsMUGHD (U : Opens (ℝ × X)) (u : ℝ × X → ℝ) : Prop :=
  D.IsUGHD F U u ∧ ∀ (U' : Opens (ℝ × X)) (u' : ℝ × X → ℝ), D.IsUGHD F U' u' → U' ≤ U

variable (F) in
/-- **The m-MGHD** (Theorem 4.80, `:1066`): an m-GHD that extends every m-GHD. -/
def IsMaximalMGHD (U : Opens (ℝ × X)) (u : ℝ × X → ℝ) : Prop :=
  D.IsMGHD F U u ∧ ∀ (U' : Opens (ℝ × X)) (u' : ℝ × X → ℝ), D.IsMGHD F U' u' → U' ≤ U ∧ EqOn u u' U'

omit [FiniteDimensional ℝ X] in
/-- The MUGHD is unique: two have the same domain and are equal on it. -/
theorem IsMUGHD.unique {D : WaveData g K Sig} {U' : Opens (ℝ × X)} {u' : ℝ × X → ℝ} (h : D.IsMUGHD F U u)
    (h' : D.IsMUGHD F U' u') : U = U' ∧ EqOn u u' U :=
  have e := le_antisymm (h'.2 _ _ h.1) (h.2 _ _ h'.1)
  ⟨e, fun _ hx ↦ h.1.2 _ _ h'.1.1 ⟨hx, e ▸ hx⟩⟩

omit [FiniteDimensional ℝ X] in
/-- « There exists a unique m-MGHD » (`:1068`): two have the same domain and are equal on it. -/
theorem IsMaximalMGHD.unique {D : WaveData g K Sig} {U' : Opens (ℝ × X)} {u' : ℝ × X → ℝ} (h : D.IsMaximalMGHD F U u)
    (h' : D.IsMaximalMGHD F U' u') : U = U' ∧ EqOn u u' U :=
  have e := le_antisymm (h'.2 _ _ h.1).1 (h.2 _ _ h'.1).1
  ⟨e, e ▸ (h.2 _ _ h'.1).2⟩

variable (hsub : IsSubluminal g)

section Smooth

variable (hg : ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × X) →L[ℝ] ℝ) ↦ g p.1 p.2))
include hg

omit [FiniteDimensional ℝ X] in
theorem Solves.isHyperbolicOn {D : WaveData g K Sig} (h : D.Solves F U u) : IsHyperbolicOn g u U :=
  h.1.isHyperbolicOn hg.continuous

include hsub in
/-- **For a subluminal `g` a GHD can be time-oriented to increasing `x⁰`**, `S` connected: its domain is then connected, and the
time orientation or its reverse is the one asked. -/
theorem IsGHD.exists_forward [PreconnectedSpace Sig] {D : WaveData g K Sig} (hD : D.IsGHD F U u) :
    ∃ (h : IsHyperbolicOn g u U) (σ : TimeOrientation (metric h)), (∀ x : U, 0 < (σ.field x : ℝ × X).1) ∧
      σ.causality.GloballyHyperbolic ∧ σ.IsTimelikeCauchyOn ∞ ⊤ (Subtype.val ⁻¹' D.surface) := by
  haveI := FiniteDimensional.proper ℝ X
  obtain ⟨hsol, hS, h, σ, hG, hC⟩ := hD
  have hC' := (D.isTimelikeCauchyOn_iff hg hsol hS σ hG).1 hC
  have hU := Causal.Causality.isPreconnected_of_isCauchySurfaceOn_of_t1_secondCountable D.isPreconnected_surface hS hC'
  rcases forall_field_fst_pos_or_neg (hsub.isSubluminalOn h) hU σ with hσ | hσ
  · exact ⟨h, σ, hσ, hG, hC⟩
  · have hG' : σ.reverse.causality.GloballyHyperbolic := by
      rw [σ.reverse_causality]; exact Causal.Causality.dual_globallyHyperbolic.2 hG
    refine ⟨h, σ.reverse, hσ, hG', (D.isTimelikeCauchyOn_iff hg hsol hS σ.reverse hG').2 ?_⟩
    rw [σ.reverse_ambientCausality]
    exact Causal.Causality.dual_isCauchySurfaceOn.2 hC'

/-- A GHD is a development of lean-causal's ERS theorems, for `D.Solves F` and `waveCausality`, that is globally
hyperbolic. -/
theorem isGHD_iff [PreconnectedSpace Sig] : D.IsGHD F U u ↔
    Causal.IsDevelopment (D.Solves F) (waveCausality hsub) D.surface U u ∧
      (waveCausality hsub u).GloballyHyperbolicOn U := by
  have key : ∀ (_ : D.Solves F U u) (_ : D.surface ⊆ U) (h : IsHyperbolicOn g u U) (σ : TimeOrientation (metric h)),
      (∀ x : U, 0 < (σ.field x : ℝ × X).1) →
      ((σ.causality.GloballyHyperbolic ∧ σ.IsTimelikeCauchyOn ∞ ⊤ (Subtype.val ⁻¹' D.surface)) ↔
        (waveCausality hsub u).IsCauchySurfaceOn U D.surface ∧ (waveCausality hsub u).GloballyHyperbolicOn U) := by
    intro hsol hS h σ hσ
    have h1 : IsForwardCausalityOf g σ.ambientCausality u U := ⟨h, σ, hσ, σ.ambientCausality_restrict_toSubtype⟩
    have h2 := (isForwardCausalityOf_iff hsub h _).1 h1
    have e : ((waveCausality hsub u).restrict U).toSubtype = σ.causality :=
      (Causal.LocalCausality.restrict_toSubtype_eq_iff_extend _).2 fun O hO x y ↦
        ⟨(h2 O hO x y).1.symm, (h2 O hO x y).2.symm⟩
    have a1 : (waveCausality hsub u).GloballyHyperbolicOn U ↔ σ.causality.GloballyHyperbolic := by
      rw [Causal.Causality.globallyHyperbolicOn_iff_toSubtype, e]
    have a2 : (waveCausality hsub u).IsCauchySurfaceOn U D.surface ↔ σ.ambientCausality.IsCauchySurfaceOn U D.surface :=
      ⟨Causal.Causality.isCauchySurfaceOn_of_agree fun V hV x y ↦ (h2 V hV x y).1.symm,
        Causal.Causality.isCauchySurfaceOn_of_agree fun V hV x y ↦ (h2 V hV x y).1⟩
    rw [a1, a2]
    exact ⟨fun H ↦ ⟨(D.isTimelikeCauchyOn_iff hg hsol hS σ H.1).1 H.2, H.1⟩,
      fun H ↦ ⟨H.2, (D.isTimelikeCauchyOn_iff hg hsol hS σ H.2).2 H.1⟩⟩
  constructor
  · intro hD
    obtain ⟨h, σ, hσ, H⟩ := hD.exists_forward hsub hg
    obtain ⟨hsol, hS, -⟩ := hD
    obtain ⟨a, b⟩ := (key hsol hS h σ hσ).1 H
    exact ⟨⟨hsol, hS, a⟩, b⟩
  · rintro ⟨⟨hsol, hS, a⟩, b⟩
    have h := Solves.isHyperbolicOn hg hsol
    obtain ⟨σ, hσ, -⟩ := exists_timeOrientation h (hsub.isSubluminalOn h)
    exact ⟨hsol, hS, h, σ, (key hsol hS h σ hσ).2 ⟨a, b⟩⟩

/-- An m-GHD is an m-development of lean-causal's ERS theorems that is globally hyperbolic for `g(u, du)`. Its global
hyperbolicity for Minkowski follows from the Cauchy hypersurface, `S` being m-acausal. -/
theorem isMGHD_iff [PreconnectedSpace Sig] (hmacausal : (minkowskiTime X).causality.IsAcausal D.surface) : D.IsMGHD F U u ↔
    Causal.IsMDevelopment (D.Solves F) (waveCausality hsub) (minkowskiTime X).causality D.surface U u ∧
      (waveCausality hsub u).GloballyHyperbolicOn U := by
  haveI := FiniteDimensional.proper ℝ X
  have hac : (minkowskiTime X).causality.IsAcausalOn U D.surface := fun x hx y hy h ↦
    hmacausal x hx y hy ((minkowskiTime X).causality.le_mono le_top h)
  rw [IsMGHD, D.isGHD_iff hsub hg]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨h1, h4.isCauchySurfaceOn_of_isLocallyAcausal (m := ⊤) (by simp) (n := ∞) (k := ∞) (by rfl) (by rfl)
      (minkowski_isCkMetric X ∞) h1.subset h3 fun q hq ↦ ⟨U, h1.subset hq, ?_⟩⟩, h2⟩
    exact fun x hx y hy h ↦ hac x hx.1 y hy.1 h
  · rintro ⟨⟨h1, h4⟩, h2⟩
    refine ⟨⟨h1, h2⟩, ?_, TimeOrientation.isTimelikeCauchyOn_of_isCauchySurfaceOn (by simp) h4⟩
    exact .of_causallyConvexIn (B := ⊤) (minkowskiTime X).causality_causallyArcConnected
      (Causal.Causality.globallyHyperbolicOn_top.2 minkowskiTime_globallyHyperbolic)
      (Causal.Causality.causallyConvexIn_of_isAcausalOn_of_secondCountable (minkowskiTime_isCausal X)
        (minkowskiTime X).causality_causallyArcConnected le_top h1.subset h4 hmacausal)

/-! ### Theorems 4.79 and 4.80 for the solutions of the equation -/

/-- What `Solves` and `waveCausality` discharge: `hcau`, `hinext` of `Quasilinear.ers_theorem_4_79` and `_4_80`. -/
theorem solves_facts (U : Opens (ℝ × X)) (u : ℝ × X → ℝ) (h : D.Solves F U u) :
    (ContDiffOn ℝ 2 u U ∧ IsForwardCausalityOf g (waveCausality hsub u) u U) ∧
      Causal.Causality.InextensibleNestedOn (waveCausality hsub u) (minkowskiTime X).causality U := by
  have h1 := Solves.isHyperbolicOn hg h
  have h2 := waveCausality_isForwardCausalityOf hsub h1
  have h3 : ∀ n : ℕ, (n : ℕ∞ω) ≤ ∞ := fun n ↦ by exact_mod_cast le_top
  exact ⟨⟨h.1.contDiffOn.of_le (h3 2), h2⟩, h2.inextensibleNestedOn (hsub.isSubluminalOn h1)
    (hg.of_le (h3 2)) (h.1.contDiffOn.of_le (h3 3))⟩

section ETT

variable [PreconnectedSpace Sig] (hmacausal : (minkowskiTime X).causality.IsAcausal D.surface)
  (hex : ∃ U u, Causal.IsDevelopment (D.Solves F) (waveCausality hsub) D.surface U u)
  (hDm : ∀ U u, Causal.IsDevelopment (D.Solves F) (waveCausality hsub) D.surface U u → ∃ W : Opens (ℝ × X), W ≤ U ∧
    D.surface ⊆ W ∧ (minkowskiTime X).causality.IsCauchySurfaceOn W D.surface)
  (hG : ∀ U u, Causal.IsMDevelopment (D.Solves F) (waveCausality hsub) (minkowskiTime X).causality D.surface U u →
    (waveCausality hsub u).GloballyHyperbolicOn U)
  (hlocal : ∀ U₁ u₁ U₂ u₂,
    Causal.IsMDevelopment (D.Solves F) (waveCausality hsub) (minkowskiTime X).causality D.surface U₁ u₁ →
    Causal.IsDevelopment (D.Solves F) (waveCausality hsub) D.surface U₂ u₂ →
      ∃ O, (waveCausality hsub u₁).IsCommonDevelopment D.surface U₁ U₂ (fun O : Opens (ℝ × X) ↦ EqOn u₁ u₂ O) O)
  (hstay : ∀ U₁ u₁ U₂ u₂,
    Causal.IsMDevelopment (D.Solves F) (waveCausality hsub) (minkowskiTime X).causality D.surface U₁ u₁ →
    Causal.IsDevelopment (D.Solves F) (waveCausality hsub) D.surface U₂ u₂ →
      ∀ O, (waveCausality hsub u₁).IsCommonDevelopment D.surface U₁ U₂ (fun O : Opens (ℝ × X) ↦ EqOn u₁ u₂ O) O →
        (waveCausality hsub u₁).FrontierStaysIn U₁ D.surface O ((U₁ ⊓ U₂ : Opens (ℝ × X)) : Set (ℝ × X)))
  (hstep : ∀ U₁ u₁ U₂ u₂,
    Causal.IsMDevelopment (D.Solves F) (waveCausality hsub) (minkowskiTime X).causality D.surface U₁ u₁ →
    Causal.IsDevelopment (D.Solves F) (waveCausality hsub) D.surface U₂ u₂ →
      ∀ O, (waveCausality hsub u₁).IsCommonDevelopment D.surface U₁ U₂ (fun O : Opens (ℝ × X) ↦ EqOn u₁ u₂ O) O →
        (waveCausality hsub u₁).SliceRestart U₁ D.surface O ((U₁ ⊓ U₂ : Opens (ℝ × X)) : Set (ℝ × X)) (fun _ ↦ ∃ O',
          (waveCausality hsub u₁).IsCommonDevelopment D.surface U₁ U₂
            (fun O : Opens (ℝ × X) ↦ EqOn u₁ u₂ O) O' ∧ O < O'))
include hmacausal hex hDm hG hlocal hstay hstep

/-- **ERS Theorem 4.79 for the solutions of a subluminal (4.61)**, « Cauchy surface » in ETT's sense. Left of the
hypotheses of `Quasilinear.ers_theorem_4_79`: `hex`, `hDm`, `hG` and the three edge hypotheses. -/
theorem ers_theorem_4_79 :
    ∃ U u, Causal.IsMaximalUniqueDevelopment (D.Solves F) (waveCausality hsub) D.surface U u :=
  Quasilinear.ers_theorem_4_79 (hg.of_le (by simp)) hsub (fun U u h ↦ (D.solves_facts hsub hg U u h).1)
    D.solves_solutionLocal D.solves_solutionsGlue (waveCausality_causalityFollows hsub)
    (fun U u h ↦ (D.solves_facts hsub hg U u h).2) hmacausal D.isPreconnected_surface hex
    (fun U u h ↦ (hDm U u h).imp fun _ H ↦ ⟨H.1, H.2.1, H.2.2, D.solves_solutionRestricts H.1 h.solves⟩)
    hG hlocal hstay hstep

/-- **ERS Theorem 4.80 for the solutions of a subluminal (4.61)**, « Cauchy surface » in ETT's sense. -/
theorem ers_theorem_4_80 :
    ∃ U u, Causal.IsMaximalMDevelopment (D.Solves F) (waveCausality hsub) (minkowskiTime X).causality D.surface U u :=
  Quasilinear.ers_theorem_4_80 (hg.of_le (by simp)) hsub (fun U u h ↦ (D.solves_facts hsub hg U u h).1)
    D.solves_solutionLocal D.solves_solutionsGlue (waveCausality_causalityFollows hsub)
    (fun U u h ↦ (D.solves_facts hsub hg U u h).2) hmacausal D.isPreconnected_surface hex
    (fun U u h ↦ (hDm U u h).imp fun _ H ↦ ⟨H.1, H.2.1, H.2.2, D.solves_solutionRestricts H.1 h.solves⟩)
    hG hlocal hstay hstep

end ETT

section Printed

variable [PreconnectedSpace Sig] (hmacausal : (minkowskiTime X).causality.IsAcausal D.surface)
  (hex : ∃ U u, D.IsGHD F U u)
  (hDm : ∀ U u, D.IsGHD F U u → ∃ W : Opens (ℝ × X), W ≤ U ∧ D.surface ⊆ W ∧
    (minkowskiTime X).causality.GloballyHyperbolicOn W ∧ (minkowskiTime X).IsTimelikeCauchyOn ∞ W D.surface)
  (hG : ∀ U u, Causal.IsDevelopment (D.Solves F) (waveCausality hsub) D.surface U u →
    (waveCausality hsub u).GloballyHyperbolicOn U)
  (hlocal : ∀ U₁ u₁ U₂ u₂, D.IsMGHD F U₁ u₁ → D.IsGHD F U₂ u₂ → ∃ O ≤ U₁ ⊓ U₂, D.IsGHD F O u₁ ∧ EqOn u₁ u₂ O)
  (hstay : ∀ U₁ u₁ U₂ u₂, D.IsMGHD F U₁ u₁ → D.IsGHD F U₂ u₂ → ∀ O ≤ U₁ ⊓ U₂, D.IsGHD F O u₁ → EqOn u₁ u₂ O →
    (waveCausality hsub u₁).FrontierStaysIn U₁ D.surface O ((U₁ ⊓ U₂ : Opens (ℝ × X)) : Set (ℝ × X)))
  (hstep : ∀ U₁ u₁ U₂ u₂, D.IsMGHD F U₁ u₁ → D.IsGHD F U₂ u₂ → ∀ O ≤ U₁ ⊓ U₂, D.IsGHD F O u₁ → EqOn u₁ u₂ O →
    (waveCausality hsub u₁).SliceRestart U₁ D.surface O ((U₁ ⊓ U₂ : Opens (ℝ × X)) : Set (ℝ × X)) (fun _ ↦
      ∃ O' ≤ U₁ ⊓ U₂, D.IsGHD F O' u₁ ∧ EqOn u₁ u₂ O' ∧ O < O'))
include hsub hmacausal hex hDm hG hlocal hstay hstep

/-- The hypotheses in the paper's words give those of `ers_theorem_4_79` and `ers_theorem_4_80`. -/
theorem printed_hypotheses :
    (∃ U u, Causal.IsMaximalUniqueDevelopment (D.Solves F) (waveCausality hsub) D.surface U u) ∧
    ∃ U u, Causal.IsMaximalMDevelopment (D.Solves F) (waveCausality hsub) (minkowskiTime X).causality
      D.surface U u := by
  have e : ∀ U u, D.IsGHD F U u ↔ Causal.IsDevelopment (D.Solves F) (waveCausality hsub) D.surface U u := fun U u ↦
    (D.isGHD_iff hsub hg).trans ⟨And.left, fun h ↦ ⟨h, hG U u h⟩⟩
  have em : ∀ U u, D.IsMGHD F U u ↔ Causal.IsMDevelopment (D.Solves F) (waveCausality hsub)
      (minkowskiTime X).causality D.surface U u := fun U u ↦
    (D.isMGHD_iff hsub hg hmacausal).trans ⟨And.left, fun h ↦ ⟨h, hG U u h.1⟩⟩
  have ec : ∀ U₁ u₁ U₂ u₂ O, D.IsMGHD F U₁ u₁ → ((waveCausality hsub u₁).IsCommonDevelopment D.surface U₁ U₂
      (fun O : Opens (ℝ × X) ↦ EqOn u₁ u₂ O) O ↔ O ≤ U₁ ⊓ U₂ ∧ D.IsGHD F O u₁ ∧ EqOn u₁ u₂ O) :=
    fun U₁ u₁ U₂ u₂ O h₁ ↦ ⟨fun h ↦ ⟨h.le, (e _ _).2 ⟨D.solves_solutionRestricts (h.le.trans inf_le_left) h₁.1.1,
      h.subset, h.cauchy⟩, h.agree⟩, fun ⟨a, b, c⟩ ↦ ⟨a, b.2.1, c, ((e _ _).1 b).cauchy⟩⟩
  have hex' := hex
  simp only [e] at hex'
  have hDm' : ∀ U u, Causal.IsDevelopment (D.Solves F) (waveCausality hsub) D.surface U u → ∃ W : Opens (ℝ × X),
      W ≤ U ∧ D.surface ⊆ W ∧ (minkowskiTime X).causality.IsCauchySurfaceOn W D.surface := fun U u h ↦ by
    obtain ⟨W, h1, h2, h3, h4⟩ := hDm U u ((e U u).2 h)
    haveI := FiniteDimensional.proper ℝ X
    refine ⟨W, h1, h2, h4.isCauchySurfaceOn_of_isLocallyAcausal (m := ⊤) (by simp) (n := ∞) (k := ∞) (by rfl) (by rfl)
      (minkowski_isCkMetric X ∞) h2 h3 fun q hq ↦ ⟨W, h2 hq, ?_⟩⟩
    exact fun x hx y hy h ↦ hmacausal x hx.1 y hy.1 ((minkowskiTime X).causality.le_mono le_top h)
  have hl : ∀ U₁ u₁ U₂ u₂, Causal.IsMDevelopment (D.Solves F) (waveCausality hsub) (minkowskiTime X).causality
      D.surface U₁ u₁ → Causal.IsDevelopment (D.Solves F) (waveCausality hsub) D.surface U₂ u₂ →
      ∃ O, (waveCausality hsub u₁).IsCommonDevelopment D.surface U₁ U₂ (fun O : Opens (ℝ × X) ↦ EqOn u₁ u₂ O) O :=
    fun U₁ u₁ U₂ u₂ h h' ↦ (hlocal U₁ u₁ U₂ u₂ ((em _ _).2 h) ((e _ _).2 h')).imp fun O H ↦
      (ec U₁ u₁ U₂ u₂ O ((em _ _).2 h)).2 H
  have hs : ∀ U₁ u₁ U₂ u₂, Causal.IsMDevelopment (D.Solves F) (waveCausality hsub) (minkowskiTime X).causality
      D.surface U₁ u₁ → Causal.IsDevelopment (D.Solves F) (waveCausality hsub) D.surface U₂ u₂ →
      ∀ O, (waveCausality hsub u₁).IsCommonDevelopment D.surface U₁ U₂ (fun O : Opens (ℝ × X) ↦ EqOn u₁ u₂ O) O →
        (waveCausality hsub u₁).FrontierStaysIn U₁ D.surface O ((U₁ ⊓ U₂ : Opens (ℝ × X)) : Set (ℝ × X)) :=
    fun U₁ u₁ U₂ u₂ h h' O hO ↦ by
      obtain ⟨a, b, c⟩ := (ec U₁ u₁ U₂ u₂ O ((em _ _).2 h)).1 hO
      exact hstay U₁ u₁ U₂ u₂ ((em _ _).2 h) ((e _ _).2 h') O a b c
  have hr : ∀ U₁ u₁ U₂ u₂, Causal.IsMDevelopment (D.Solves F) (waveCausality hsub) (minkowskiTime X).causality
      D.surface U₁ u₁ → Causal.IsDevelopment (D.Solves F) (waveCausality hsub) D.surface U₂ u₂ →
      ∀ O, (waveCausality hsub u₁).IsCommonDevelopment D.surface U₁ U₂ (fun O : Opens (ℝ × X) ↦ EqOn u₁ u₂ O) O →
        (waveCausality hsub u₁).SliceRestart U₁ D.surface O ((U₁ ⊓ U₂ : Opens (ℝ × X)) : Set (ℝ × X)) (fun _ ↦ ∃ O',
          (waveCausality hsub u₁).IsCommonDevelopment D.surface U₁ U₂
            (fun O : Opens (ℝ × X) ↦ EqOn u₁ u₂ O) O' ∧ O < O') :=
    fun U₁ u₁ U₂ u₂ h h' O hO p hp hq ↦ by
      obtain ⟨a, b, c⟩ := (ec U₁ u₁ U₂ u₂ O ((em _ _).2 h)).1 hO
      obtain ⟨O', a', b', c', d'⟩ := hstep U₁ u₁ U₂ u₂ ((em _ _).2 h) ((e _ _).2 h') O a b c p hp hq
      exact ⟨O', (ec U₁ u₁ U₂ u₂ O' ((em _ _).2 h)).2 ⟨a', b', c'⟩, d'⟩
  exact ⟨D.ers_theorem_4_79 hsub hg hmacausal hex' hDm' (fun U u h ↦ hG U u h.1) hl hs hr,
    D.ers_theorem_4_80 hsub hg hmacausal hex' hDm' (fun U u h ↦ hG U u h.1) hl hs hr⟩

/-- **ERS Theorem 4.79 in the paper's words**: the data of a subluminal (4.61) on a connected `S`, acausal for Minkowski,
have an MUGHD, a GHD of `:814`. Hypotheses that remain: `hex`, Theorem 4.75; `hDm`, O'Neill 14.38 and 14.43 as cited at
`:1061`; `hG`, a development with a Cauchy surface is globally hyperbolic; `hlocal`, Prop. 4.63 as printed; `hstay`,
`hstep`, Steps 2 to 5 of the proof of Theorem 4.64. -/
theorem ers_theorem_4_79_printed : ∃ U u, D.IsMUGHD F U u := by
  have e : ∀ U u, D.IsGHD F U u ↔ Causal.IsDevelopment (D.Solves F) (waveCausality hsub) D.surface U u := fun U u ↦
    (D.isGHD_iff hsub hg).trans ⟨And.left, fun h ↦ ⟨h, hG U u h⟩⟩
  have := (D.printed_hypotheses hsub hg hmacausal hex hDm hG hlocal hstay hstep).1
  simp only [IsMUGHD, IsUGHD, e]
  exact this

/-- **ERS Theorem 4.80 in the paper's words**: the same data have an m-MGHD; it is unique (`IsMaximalMGHD.unique`). The
hypotheses that remain are those of `ers_theorem_4_79_printed`. -/
theorem ers_theorem_4_80_printed : ∃ U u, D.IsMaximalMGHD F U u := by
  have em : ∀ U u, D.IsMGHD F U u ↔ Causal.IsMDevelopment (D.Solves F) (waveCausality hsub)
      (minkowskiTime X).causality D.surface U u := fun U u ↦
    (D.isMGHD_iff hsub hg hmacausal).trans ⟨And.left, fun h ↦ ⟨h, hG U u h.1⟩⟩
  have := (D.printed_hypotheses hsub hg hmacausal hex hDm hG hlocal hstay hstep).2
  simp only [IsMaximalMGHD, em]
  exact this

end Printed

end Smooth

end WaveData

end Quasilinear

end Lorentz
