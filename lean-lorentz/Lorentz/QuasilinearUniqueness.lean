import Lorentz.QuasilinearLocal.Proposition
import Lorentz.QuasilinearSlice.Smooth

/-!
# ERS, Theorem 4.64, Remark 4.67 and Corollaries 4.68, 4.69, 4.71, as printed

Programme target T-loc-quasilinear-uniqueness (`programme/roadmap.toml`; layer 3, model `quasilinear`).
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`.

* **`ersthm:ThmUnique`** — Theorem 4.64, `:858–860`: `Lorentz.Quasilinear.WaveData.ers_theorem_4_64`.
* **`ersrem:RemTime`** — Remark 4.67, `:914–916`: `Lorentz.Quasilinear.WaveData.ers_remark_4_67`.
* **`erscor:CorDisCon`** — Corollary 4.68, `:921–923`: `Lorentz.Quasilinear.WaveData.ers_corollary_4_68`.
* **`erscor:globally_defined_globally_hyperbolic`** — Corollary 4.69, `:926–928`: `Lorentz.Quasilinear.WaveData.ers_corollary_4_69`.
* **`erscor:CorSupLum`** — Corollary 4.71, `:959–963`: `Lorentz.Quasilinear.WaveData.ers_corollary_4_71`.

> Let $u_1 : U_1 \to \R$ and $u_2 : U_2 \to \R$ be two globally hyperbolic developments of \eqref{QuasilinearEq} arising from the same
> initial data given on a connected hypersurface $S \subseteq \R^{d+1}$. Assume that $U_1 \cap U_2$ is connected. Then $u_1$ and $u_2$
> agree on $U_1 \cap U_2$.
> (Theorem 4.64)

> Let us remark that the proof in particular shows that under the assumptions of Theorem \ref{ThmUnique} the intersection $U_1 \cap U_2$
> is the maximal common globally hyperbolic development of $u_1 : U_1 \to \R$ and $u_2 : U_2 \to \R$. If we fix a choice of normal of the
> initial data hypersurface $S$ and stipulate that it is future directed in $U_1$ as well as in $U_2$, then it follows in particular that
> a point $x \in U_1 \cap U_2$, which lies to the future of $S$ in $U_1$, also lies to the future of $S$ in $U_2$. Similarly for the past.
> (Remark 4.67)

> Let $u_1 : U_1 \to \R$ and $u_2 : U_2 \to \R$ be two globally hyperbolic developments of \eqref{QuasilinearEq} arising from the same
> initial data on a connected hypersurface $S \subseteq \R^{d+1}$. If there exists an $x \in U_1 \cap U_2$ with $u_1(x) \neq u_2(x)$, then
> $U_1 \cap U_2$ is not connected.
> (Corollary 4.68)

> Let $u_1 : \R^{d+1} \to \R$ be a globally defined globally hyperbolic development of \eqref{QuasilinearEq} arising from some initial
> data on a connected hypersurface $S \subseteq \R^{d+1}$. Let $u_2 : U_2 \to \R$ be another globally hyperbolic development of
> \eqref{QuasilinearEq} of the same initial data. Then $u_1|_{U_2} = u_2$.
> (Corollary 4.69)

> Assume that there exists a vector field $T$ on $\R^{d+1}$ such that $T$ is timelike with respect to $g^{\mu \nu}(u, d u)$ for all $u, d
> u$, where $g$ is as in \eqref{QuasilinearEq} and that initial data is posed on a connected hypersurface $S$ which has the property that
> every maximal integral curve of $T$ intersects $S$ at most once. Given two globally hyperbolic developments $u_1 : U_1 \to \R$ and $u_2
> : U_2 \to \R$, we then have $u_1(x) = u_2(x)$ for all $x \in U_1 \cap U_2$.
> (Corollary 4.71)

## Hypothesis checklist

| paper | here |
|---|---|
| `g` smooth, Lorentz metric valued (`:812`) | ✓ smooth in all its arguments; ⚠ weakened: Lorentzian along the two solutions only, the hyperbolic solutions of the footnote; covariant components |
| `F` smooth, `F(0, 0) = 0` (`:812`) | ✓ smooth; `F(0, 0) = 0` ⚠ not asked |
| two GHDs of the same data on `S` (`:814`) | ✓ `D.IsGHD F Uᵢ uᵢ`: some time orientation, `(Uᵢ, g(uᵢ, duᵢ))` globally hyperbolic, `S` met in exactly one point by every inextendible timelike curve, piecewise smooth (O'Neill's notion; the paper gives no definition, and joins two timelike curves into one at `:981`) |
| `S` a connected hypersurface | ✓ embedded, without boundary; `[PreconnectedSpace Sig]`, ⚠ weakened: `S = ∅` allowed, but not in 4.71 (`[Nonempty Sig]`), « connected » containing « non-empty » |
| `U₁ ∩ U₂` connected (4.64, 4.67) | ✓ carried, `∅` allowed |
| a normal of `S`, future-directed in `U₁` and in `U₂` (`:915`) | ✓ `n p`, timelike and future-directed for both; ⚠ weakened: that it is orthogonal to `S` is not asked |
| « the maximal common globally hyperbolic development » (`:868`, `:915`) | ✓ the greatest for inclusion among the domains of the common GHDs `v` (`:819`) |
| « lies to the future of `S` in `U₁` » (`:915`) | ✓ both readings: `J⁺(S, U₁)`, `I⁺(S, U₁)` |
| `T` a vector field timelike for `g^{μν}(u, du)`, all `u, du` (4.71) | ✓ `IsTimelikeField g T`, at the values where `g` is Lorentzian; ⚠ weakened: `T` of class C¹ |
| every maximal integral curve of `T` meets `S` at most once (4.71) | ✓ at most one point |

## SCOPE (disclosed)

* No cited hypothesis. The uniqueness theorem of `:843` is `Lorentz.Quasilinear.smoothUniqueNear`; Proposition 4.63 is `WaveData.ers_prop_4_63_printed`.
* No open question on Cauchy surfaces enters: `S` is spacelike, so the notion by timelike curves and ETT's agree in a GHD (`WaveData.isTimelikeCauchyOn_iff`). If
  only the timelike curves without corners were counted, a GHD would ask less of `S`; that reading is not treated.
* Instances: `exU_eqOn_of_isGHD`, 4.71 for a metric that depends on `u` and `du`; the others, 4.68 included, in `Lorentz.QuasilinearUniqueness.Examples`: two
  GHDs of the same data that differ on their overlap. So `U₁ ∩ U₂` connected cannot be dropped from 4.64.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

universe u v w

private theorem natCast_le_infty (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top

/-- On an open `W` globally hyperbolic for a C² metric with Cauchy surface `S`: `I⁺(S)` is `J⁺(S) ∖ S`, and `I⁻(S)` is `J⁻(S) ∖ S`. -/
theorem _root_.Lorentz.TimeOrientation.ambient_mem_Iplus_iff {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {W : Opens E} {k : Metric E W} (hk : k.IsCkMetric 2) (σ : TimeOrientation k) {S : Set E}
    (hG : σ.causality.GloballyHyperbolic) (hS : σ.causality.IsCauchySurface (Subtype.val ⁻¹' S)) {x : E} (hx : x ∈ W) :
    (x ∈ σ.ambientCausality.Iplus W S ↔ x ∈ σ.ambientCausality.Jplus W S ∧ x ∉ S) ∧
      (x ∈ σ.ambientCausality.Iminus W S ↔ x ∈ σ.ambientCausality.Jminus W S ∧ x ∉ S) := by
  haveI := FiniteDimensional.proper ℝ E
  have hC := σ.causality_causallyArcConnected
  have hP : σ.causality.PushUp := σ.causality_pushUp (hk.of_le (by norm_num)).isLocallyLipschitz
  have hac : σ.causality.IsAcausal (Subtype.val ⁻¹' S) := hS.isAcausal_of_t1_secondCountable hC
  have key : ∀ (C : Causal.Causality W), C.IsCausal → C.CausallyArcConnected → C.PushUp → C.ChronalNeighbours →
      C.IsCauchySurface (Subtype.val ⁻¹' S) → (∀ y : W, ¬ C.lt ⊤ y y) →
      ((∃ s, ∃ h : s ∈ W, s ∈ S ∧ C.lt ⊤ ⟨s, h⟩ ⟨x, hx⟩) ↔ (∃ s, ∃ h : s ∈ W, s ∈ S ∧ C.le ⊤ ⟨s, h⟩ ⟨x, hx⟩) ∧ x ∉ S) := by
    intro C c1 c2 c3 c4 c5 c6
    constructor
    · rintro ⟨s, h, hs, hsx⟩
      refine ⟨⟨s, h, hs, C.le_of_lt hsx⟩, fun hxS ↦ c6 ⟨x, hx⟩ ?_⟩
      have e := (c5.isAcausal_of_t1_secondCountable c2) ⟨s, h⟩ hs ⟨x, hx⟩ hxS (C.le_of_lt hsx)
      rwa [e] at hsx
    · rintro ⟨⟨s, h, hs, hsx⟩, hxS⟩
      obtain ⟨z, -, hz⟩ := c4.1 ⊤ ⟨x, hx⟩ trivial
      obtain ⟨t, ht, htx⟩ := c5.mem_Iplus_of_mem_Jplus_diff c1 c2 c3 ⟨z, ⟨x, hx⟩, rfl, hz⟩ ⟨⟨⟨s, h⟩, hs, hsx⟩, hxS⟩
      exact ⟨t.1, t.2, ht, htx⟩
  have hN := σ.causality_chronalNeighbours
  have hirr : ∀ y : W, ¬ σ.causality.lt ⊤ y y := fun y ↦ TimeOrientation.not_lt_self_of_isCausal hG.1 y
  have a := key _ hG.1 hC hP hN hS hirr
  have b := key σ.causality.dual (fun _ _ h h' ↦ hG.1 h' h) (Causal.Causality.dual_causallyArcConnectedOn.2 hC)
    (Causal.Causality.dual_pushUp.2 hP) (Causal.Causality.dual_chronalNeighbours.2 hN) (Causal.Causality.dual_isCauchySurfaceOn.2 hS) hirr
  have e : Causal.preimageOpens (continuous_subtype_val (p := (· ∈ W))) W = ⊤ := by
    ext z; exact ⟨fun _ ↦ trivial, fun _ ↦ z.2⟩
  have hle : ∀ y z : W, σ.ambientCausality.le W y z ↔ σ.causality.le ⊤ y z := fun y z ↦ by
    rw [σ.ambientCausality_le_iff le_rfl, e]
  have hlt : ∀ y z : W, σ.ambientCausality.lt W y z ↔ σ.causality.lt ⊤ y z := fun y z ↦ by
    rw [σ.ambientCausality_lt_iff le_rfl, e]
  constructor
  · refine Iff.trans ⟨fun ⟨s, hs, h⟩ ↦ ?_, fun ⟨s, h, hs, h'⟩ ↦ ⟨s, hs, (hlt ⟨s, h⟩ ⟨x, hx⟩).2 h'⟩⟩ (a.trans (and_congr_left fun _ ↦
      ⟨fun ⟨s, h, hs, h'⟩ ↦ ⟨s, hs, (hle ⟨s, h⟩ ⟨x, hx⟩).2 h'⟩, fun ⟨s, hs, h⟩ ↦ ?_⟩))
    · have h0 := σ.ambientCausality.lt_mem_left h
      exact ⟨s, h0, hs, (hlt ⟨s, h0⟩ ⟨x, hx⟩).1 h⟩
    · have h0 := σ.ambientCausality.le_mem_left h
      exact ⟨s, h0, hs, (hle ⟨s, h0⟩ ⟨x, hx⟩).1 h⟩
  · refine Iff.trans ⟨fun ⟨s, hs, h⟩ ↦ ?_, fun ⟨s, h, hs, h'⟩ ↦ ⟨s, hs, (hlt ⟨x, hx⟩ ⟨s, h⟩).2 h'⟩⟩ (b.trans (and_congr_left fun _ ↦
      ⟨fun ⟨s, h, hs, h'⟩ ↦ ⟨s, hs, (hle ⟨x, hx⟩ ⟨s, h⟩).2 h'⟩, fun ⟨s, hs, h⟩ ↦ ?_⟩))
    · have h0 := σ.ambientCausality.lt_mem_right h
      exact ⟨s, h0, hs, (hlt ⟨x, hx⟩ ⟨s, h0⟩).1 h⟩
    · have h0 := σ.ambientCausality.le_mem_right h
      exact ⟨s, h0, hs, (hle ⟨x, hx⟩ ⟨s, h0⟩).1 h⟩

namespace WaveData

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → (V →L[ℝ] ℝ) → ℝ}
  {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w}
  [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] {D : WaveData g K Sig}
  {u₁ u₂ : V → ℝ} {U₁ U₂ : Opens V}
  (hg : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2)) (hF : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ F p.1 p.2))
include hg hF

variable [PreconnectedSpace Sig]

/-- **ERS Theorem 4.64** (`ghd_02_19.tex:858`): two GHDs of the same data on a connected `S`, with `U₁ ∩ U₂` connected, agree on
`U₁ ∩ U₂`. -/
theorem ers_theorem_4_64 (h₁ : D.IsGHD F U₁ u₁) (h₂ : D.IsGHD F U₂ u₂)
    (hconn : IsPreconnected ((U₁ ⊓ U₂ : Opens V) : Set V)) : EqOn u₁ u₂ (U₁ ⊓ U₂ : Opens V) :=
  (ers_theorem_4_64_of_prop_4_63 hg hF h₁ h₂ hconn (ers_prop_4_63_printed hg hF h₁ h₂)).1

/-- **ERS Remark 4.67** (`ghd_02_19.tex:914`), `U₁ ∩ U₂` connected. First, `U₁ ∩ U₂` is the maximal common GHD: it is the domain of a GHD
`v` with `v = u₁` and `v = u₂` on it, and contains the domain of every other one. Second, `n` is a normal of `S`, future-directed in `U₁` for `σ₁` and in
`U₂` for `σ₂` (that it is orthogonal to `S` is not used): a point of `U₁ ∩ U₂` to the future of `S` in `U₁` is to the future of `S` in `U₂`, « future »
being `J⁺` or `I⁺`; similarly for the past. -/
theorem ers_remark_4_67 (h₁ : D.IsGHD F U₁ u₁) (h₂ : D.IsGHD F U₂ u₂)
    (hconn : IsPreconnected ((U₁ ⊓ U₂ : Opens V) : Set V)) :
    IsGreatest {O : Opens V | ∃ v, D.IsGHD F O v ∧ O ≤ U₁ ⊓ U₂ ∧ EqOn v u₁ O ∧ EqOn v u₂ O} (U₁ ⊓ U₂) ∧
    ∀ {k₁ : IsHyperbolicOn g u₁ U₁} {k₂ : IsHyperbolicOn g u₂ U₂} (σ₁ : TimeOrientation (metric k₁))
      (σ₂ : TimeOrientation (metric k₂)) (n : Sig → V),
      (∀ p, σ₁.IsFutureTimelike (x := ⟨D.emb p, h₁.2.1 ⟨p, rfl⟩⟩) (n p)) →
      (∀ p, σ₂.IsFutureTimelike (x := ⟨D.emb p, h₂.2.1 ⟨p, rfl⟩⟩) (n p)) → ∀ x ∈ U₁ ⊓ U₂,
        (x ∈ σ₁.ambientCausality.Jplus U₁ D.surface → x ∈ σ₂.ambientCausality.Jplus U₂ D.surface) ∧
        (x ∈ σ₁.ambientCausality.Jminus U₁ D.surface → x ∈ σ₂.ambientCausality.Jminus U₂ D.surface) ∧
        (x ∈ σ₁.ambientCausality.Iplus U₁ D.surface → x ∈ σ₂.ambientCausality.Iplus U₂ D.surface) ∧
        (x ∈ σ₁.ambientCausality.Iminus U₁ D.surface → x ∈ σ₂.ambientCausality.Iminus U₂ D.surface) := by
  haveI := FiniteDimensional.proper ℝ V
  have hl := ers_prop_4_63_printed hg hF h₁ h₂
  have key := ers_theorem_4_64_of_prop_4_63 hg hF h₁ h₂ hconn hl
  refine ⟨⟨⟨u₁, key.2.1.2.1, le_rfl, fun _ _ ↦ rfl, key.1⟩, fun O ⟨_, _, hO, _⟩ ↦ hO⟩, ?_⟩
  intro k₁ k₂ σ₁ σ₂ n hn₁ hn₂ x hx
  have hσ : σ₁.SameFutureOn σ₂ D.surface := by
    rintro _ a₁ a₂ ⟨p, rfl⟩
    have he : field g u₁ (D.emb p) = field g u₂ (D.emb p) := by
      unfold field
      rw [(h₁.1.2 p a₁).1, (h₁.1.2 p a₁).2, (h₂.1.2 p a₂).1, (h₂.1.2 p a₂).2]
    exact (sameOrientationAt_iff_sameFutureOn σ₁ σ₂ a₁ a₂ he).1 ⟨a₁, a₂, n p, hn₁ p, hn₂ p⟩ _ a₁ a₂ rfl
  have hJ := ers_remark_4_67_of_prop_4_63 hg hF h₁ h₂ σ₁ σ₂ hσ hconn hl x hx
  -- `I^±` from `J^±`: a point of `I^±(S)` is not in `S`
  have hk : ∀ {w : V → ℝ} {W : Opens V} (h : D.IsGHD F W w) {k : IsHyperbolicOn g w W} (σ : TimeOrientation (metric k)), x ∈ W →
      (x ∈ σ.ambientCausality.Iplus W D.surface ↔ x ∈ σ.ambientCausality.Jplus W D.surface ∧ x ∉ D.surface) ∧
        (x ∈ σ.ambientCausality.Iminus W D.surface ↔ x ∈ σ.ambientCausality.Jminus W D.surface ∧ x ∉ D.surface) := fun h k σ hxW ↦ by
    obtain ⟨a, b⟩ := h.ambient hg σ le_rfl
    exact σ.ambient_mem_Iplus_iff ((metric_isCkMetric k hg (h.1.1.contDiffOn.of_le (by rfl))).of_le (natCast_le_infty 2))
      (σ.ambientCausality_globallyHyperbolicOn_iff.1 a) (σ.ambientCausality_isCauchySurfaceOn_iff.1 b) hxW
  obtain ⟨a₁, b₁⟩ := hk h₁ σ₁ hx.1
  obtain ⟨a₂, b₂⟩ := hk h₂ σ₂ hx.2
  exact ⟨hJ.1, hJ.2, fun h ↦ a₂.2 ⟨hJ.1 (a₁.1 h).1, (a₁.1 h).2⟩, fun h ↦ b₂.2 ⟨hJ.2 (b₁.1 h).1, (b₁.1 h).2⟩⟩

/-- **ERS Corollary 4.68** (`ghd_02_19.tex:921`). -/
theorem ers_corollary_4_68 (h₁ : D.IsGHD F U₁ u₁) (h₂ : D.IsGHD F U₂ u₂) (hx : ∃ x ∈ U₁ ⊓ U₂, u₁ x ≠ u₂ x) :
    ¬ IsConnected ((U₁ ⊓ U₂ : Opens V) : Set V) := fun h ↦
  ers_corollary_4_68_of_prop_4_63 hg hF h₁ h₂ (ers_prop_4_63_printed hg hF h₁ h₂) hx h.isPreconnected

/-- **ERS Corollary 4.69** (`ghd_02_19.tex:926`). -/
theorem ers_corollary_4_69 (h₁ : D.IsGHD F ⊤ u₁) (h₂ : D.IsGHD F U₂ u₂) : EqOn u₁ u₂ U₂ :=
  ers_corollary_4_69_of_prop_4_63 hg hF h₁ h₂ (by simpa only [top_inf_eq] using ers_prop_4_63_printed hg hF h₁ h₂)

/-- **ERS Corollary 4.71** (`ghd_02_19.tex:959`). -/
theorem ers_corollary_4_71 [Nonempty Sig] {T : V → V} (hT : ContDiff ℝ 1 T) (hgT : IsTimelikeField g T)
    (honce : ∀ I γ, IsMaximalIntegralCurve T I γ → (γ '' I ∩ D.surface).Subsingleton)
    (h₁ : D.IsGHD F U₁ u₁) (h₂ : D.IsGHD F U₂ u₂) : ∀ x ∈ U₁ ⊓ U₂, u₁ x = u₂ x :=
  ers_corollary_4_71_of_prop_4_63 hg hF h₁ h₂ hT hgT honce (ers_prop_4_63_printed hg hF h₁ h₂)

end WaveData

/-- **Corollary 4.71 for a metric that depends on `u` and `du`**, `g(u, du) = -dt² + (1 + u² + (∂₀u)²) |dx|²`, `F = 0`, `T = (1 + t²) ∂₀`: every GHD of the data of
`u = t` on `{t = 0}` is `t` on every band `{a < t < b}`. No hypothesis is left. -/
theorem exU_eqOn_of_isGHD (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] {a b : ℝ}
    (ha : a < 0) (hb : 0 < b) {U₂ : Opens (ℝ × X)} {u₂ : ℝ × X → ℝ} (h₂ : (exData X).IsGHD (fun _ _ ↦ 0) U₂ u₂) :
    ∀ x ∈ band X a b ⊓ U₂, exU X x = u₂ x := by
  haveI : PreconnectedSpace X := inferInstance
  refine WaveData.ers_corollary_4_71 (contDiff_exG X ∞) contDiff_const (contDiff_exT X) (exG_isTimelikeField X) (fun I γ hγ ↦ ?_)
    (exData_isGHD X ha hb) h₂
  rw [exData_surface]
  exact exT_subsingleton X hγ

end Quasilinear

end Lorentz
