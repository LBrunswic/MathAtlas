import Lorentz.BornInfeldGHDs.Regions

/-!
# Two globally hyperbolic developments of the same data that differ: ERS 1802.03020, Theorem 3.45

Programme target T-loc-born-infeld-ghds (`programme/roadmap.toml`; layer 3, model `quasilinear`).
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/labeled/ghd_02_19.tex` (same line numbers as `legacy/orig`).

* **`ersthm:ThmNonUniqueness`** — Theorem 3.45, `:560–562`: `Lorentz.Quasilinear.BornInfeld.ers_theorem_3_45`.
* **`ersrem:emphasise_two_ghds_constructed`** — Remark 3.55, `:728–730`: `Lorentz.Quasilinear.BornInfeld.ers_remark_smooth`.

> For the equation \eqref{Eqc1} there exist two GHDs $\Phi_a : U_a \to \R$ and $\Phi_b : U_b \to \R$ of the same initial data posed on $\{x^0=0\}$ such that
> there exists an $x \in U_a \cap U_b$ with $\Phi_a(x) \neq \Phi_b(x)$.
> (Theorem 3.45, `:560–562`)

> We emphasise that the two GHDs constructed in the proof of Theorem \ref{ThmNonUniqueness} are \emph{smooth}. Hence, the non-uniqueness mechanism
> exhibited does not stem from a loss of regularity of the solution.
> (Remark 3.55, `:728–730`)

* `ers_theorem_3_45`: the theorem as printed. `ers_theorem_3_45_expanded`: its equation written out, (3.40).
* `ers_theorem_3_45_construction`: the paper's construction, `φ' = a e^{-x²}` for every `a > 1`, `V_a` and `V_b` as printed, every `ρ₀` and `T` large, data on
  `{x⁰ = -T}`. `ers_theorem_3_45_construction_zero`: the same moved to `{x⁰ = 0}`.
* `ers_remark_smooth`: the remark, for the developments of the construction: they are of class `C^∞`, and so are the data, and they differ. This is the first sentence of the
  remark and what the second (« Hence ») infers from it.
* `isGHD_facts`: in any globally hyperbolic development for `c > 0`, `S` connected: `S` is also a Cauchy surface in ETT's sense, the domain is connected, and the ladder's
  `curve_nested` holds, `Causal.Causality.CurveNestedOn` in Minkowski's causality.
* `ers_theorem_3_45_not_isConnected`: `U_a ∩ U_b` is not connected (Corollary 4.68 applied; `ghd_02_19.tex:531`). So `curve_nested` holds for both
  developments and does not give uniqueness.

## Hypothesis checklist

| paper | here |
|---|---|
| the equation (3.40), `c = 1` | ✓ `IsSolution (biForm 1) 0`, equivalent to (3.40) by `isSolution_biForm_iff_expanded`; the construction for every `c > 0`, the same equation |
| a GHD (`:115`, `:814`) | ✓ `WaveData.IsGHD`: a smooth hyperbolic solution on an open `U ⊇ S`, with the data on `S`, globally hyperbolic with Cauchy surface `S` |
| the domain of a hyperbolic solution is connected (`:100`) | ✓ `IsConnected`, in the conclusions; not a clause of `IsGHD` |
| the same initial data | ✓ one `D : WaveData`, the value and the differential on `{x⁰ = 0}` |
| `a > 1` | ✓ every `a > 1` in the construction |

## SCOPE (disclosed)

* « Cauchy surface », not defined in the paper, is read in `IsGHD` by the inextendible timelike curves, piecewise smooth, as for Theorem 4.64. The theorem asserts existence, so this
  is the strong reading: each inextendible timelike curve without corners is one of these curves. The two developments also have `S` as a Cauchy surface in ETT's sense, for all the
  inextensible causal curves (`isGHD_facts`, `ers_theorem_3_45_not_isConnected`). The theorem depends on none of these choices.
* The domain of any GHD for `c > 0`, `S` connected, is connected (`isGHD_facts`).
* Step 4 of the paper compares the gradients of the two solutions near the circle. Here the values differ at every point with one preimage in `V_a` and another in
  `V_b` (`hodographSolution_ne`), so Lemma 3.25 is not used.
* The rest of the paper's remarks (`:731–736`: maximal developments, compact support) is not here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter MeasureTheory Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

namespace BornInfeld

/-! ### Facts on the developments -/

section Facts

universe v w

variable {c : ℝ} {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w} [TopologicalSpace Sig] [ChartedSpace K Sig]
  [IsManifold 𝓘(ℝ, K) ∞ Sig] [PreconnectedSpace Sig] {D : WaveData (biForm c) K Sig} {U : Opens (ℝ × ℝ)} {Φ : ℝ × ℝ → ℝ}

/-- **A globally hyperbolic development of the subluminal Born–Infeld equation, `c > 0`**, `S` connected. Time-oriented to increasing `x⁰`, it is globally
hyperbolic; `S` is a Cauchy surface in ETT's sense, for all the inextensible causal curves, and for the inextendible timelike ones; the domain is connected; and
**`curve_nested`**: its causal curves are causal for Minkowski's metric. -/
theorem isGHD_facts (hc : 0 < c) (hD : D.IsGHD (fun _ _ ↦ 0) U Φ) :
    ∃ (h : IsHyperbolicOn (biForm c) Φ U) (σ : TimeOrientation (metric h)), (∀ x : U, 0 < (σ.field x : ℝ × ℝ).1) ∧
      σ.causality.GloballyHyperbolic ∧ σ.IsTimelikeCauchyOn ∞ ⊤ (Subtype.val ⁻¹' D.surface) ∧
      σ.ambientCausality.IsCauchySurfaceOn U D.surface ∧ IsPreconnected (U : Set (ℝ × ℝ)) ∧
      Causal.Causality.CurveNestedOn σ.ambientCausality (minkowskiTime ℝ).causality U := by
  have hsub := biForm_isSubluminal hc
  have hg := contDiff_biForm c ∞
  obtain ⟨h, σ, hσ, hG, hC⟩ := hD.exists_forward hsub hg
  have hC' := (D.isTimelikeCauchyOn_iff hg hD.1 hD.2.1 σ hG).1 hC
  exact ⟨h, σ, hσ, hG, hC, hC', Causal.Causality.isPreconnected_of_isCauchySurfaceOn_of_t1_secondCountable D.isPreconnected_surface hD.2.1 hC',
    curveNestedOn_minkowski (hsub.isSubluminalOn h) hσ⟩

end Facts

/-! ### Two regions with a crossing -/

variable {Φ₁ Φ₂ : ℝ → ℝ} {c t T : ℝ}

/-- Two regions, and a point with one preimage in each: two globally hyperbolic developments of the same data that differ. -/
theorem IsGHDRegion.exists_two_developments_ne (h : IsProfile Φ₁ Φ₂) (m₁ : StrictMono Φ₁) (m₂ : StrictMono Φ₂) {Va Vb : Opens (ℝ × ℝ)}
    (ha : IsGHDRegion Φ₁ Φ₂ t Va) (hb : IsGHDRegion Φ₁ Φ₂ t Vb) (hc : 0 < c)
    (hx : ∃ p ∈ Va, ∃ q ∈ Vb, p ≠ q ∧ hodograph Φ₁ Φ₂ p = hodograph Φ₁ Φ₂ q) :
    ∃ (D : WaveData (biForm c) ℝ ℝ) (Ua Ub : Opens (ℝ × ℝ)), D.surface = {x | x.1 = t} ∧
      (Ua : Set (ℝ × ℝ)) = hodographPt Φ₁ Φ₂ '' Va ∧ (Ub : Set (ℝ × ℝ)) = hodographPt Φ₁ Φ₂ '' Vb ∧
      IsConnected (Ua : Set (ℝ × ℝ)) ∧ IsConnected (Ub : Set (ℝ × ℝ)) ∧
      D.IsGHD (fun _ _ ↦ 0) Ua (hodographSolution Φ₁ Φ₂ Va) ∧ D.IsGHD (fun _ _ ↦ 0) Ub (hodographSolution Φ₁ Φ₂ Vb) ∧
      ∃ x ∈ Ua ⊓ Ub, hodographSolution Φ₁ Φ₂ Va x ≠ hodographSolution Φ₁ Φ₂ Vb x := by
  obtain ⟨D, Ua, Ub, h1, h2, h3, h4, h5⟩ := ha.exists_two_developments h hb hc
  obtain ⟨p, hp, q, hq, hpq, he⟩ := hx
  have hcon : ∀ {V : Opens (ℝ × ℝ)}, IsGHDRegion Φ₁ Φ₂ t V → ∀ {p}, p ∈ V → IsConnected (hodographPt Φ₁ Φ₂ '' V) := fun hV _ hp ↦
    (show IsConnected (_ : Set (ℝ × ℝ)) from ⟨⟨_, hp⟩, hV.past.isPreconnected⟩).image _ h.contDiff_hodographPt.continuous.continuousOn
  refine ⟨D, Ua, Ub, h1, h2, h3, h2 ▸ hcon ha hp, h3 ▸ hcon hb hq, h4, h5, hodographPt Φ₁ Φ₂ p, ⟨?_, ?_⟩,
    hodographSolution_ne h m₁ m₂ ha.injOn hb.injOn hp hq hpq he⟩
  · rw [h2]; exact mem_image_of_mem _ hp
  · rw [h3, show hodographPt Φ₁ Φ₂ p = hodographPt Φ₁ Φ₂ q from congrArg nullCoord.symm he]
    exact mem_image_of_mem _ hq

theorem exists_crossing_shift (T : ℝ) {Va Vb : Opens (ℝ × ℝ)}
    (hx : ∃ p ∈ Va, ∃ q ∈ Vb, p ≠ q ∧ hodograph Φ₁ Φ₂ p = hodograph Φ₁ Φ₂ q) :
    ∃ p ∈ shiftRegion T Va, ∃ q ∈ shiftRegion T Vb, p ≠ q ∧
      hodograph (fun x ↦ Φ₁ (x + T)) (fun x ↦ Φ₂ (x + -T)) p = hodograph (fun x ↦ Φ₁ (x + T)) (fun x ↦ Φ₂ (x + -T)) q := by
  obtain ⟨p, hp, q, hq, hpq, he⟩ := hx
  have e : ∀ p : ℝ × ℝ, ((p.1 - T + T, p.2 + T + -T) : ℝ × ℝ) = p := fun p ↦ by ext <;> simp
  refine ⟨(p.1 - T, p.2 + T), ?_, (q.1 - T, q.2 + T), ?_, fun h1 ↦ hpq ?_, ?_⟩
  · change (p.1 - T + T, p.2 + T + -T) ∈ Va; rwa [e]
  · change (q.1 - T + T, q.2 + T + -T) ∈ Vb; rwa [e]
  · simp only [Prod.mk.injEq, sub_left_inj, add_left_inj] at h1; exact Prod.ext h1.1 h1.2
  · rw [hodograph_shift, hodograph_shift]; simp only [e, he]

/-! ### The construction of the paper -/

/-- `V_a` for the profile `φ`, as an open set. -/
def IsBump.openA {φ : ℝ → ℝ} {r : ℝ} (h : IsBump φ r) (p : ℝ × ℝ) (ρ₀ : ℝ) : Opens (ℝ × ℝ) := ⟨regionA φ r p ρ₀, h.isOpen_regionA⟩

/-- `V_b` for the profile `φ`, as an open set. -/
def IsBump.openB {φ : ℝ → ℝ} {r : ℝ} (h : IsBump φ r) (p : ℝ × ℝ) : Opens (ℝ × ℝ) := ⟨regionB φ r p, h.isOpen_regionB⟩

/-- **The construction of the proof of Theorem 3.45** (`ghd_02_19.tex:564–724`), with data on `{x⁰ = -T}`. `φ' = a e^{-x²}`, `a > 1`; `r₀ = √(2 log a)`; `p = (ρ_c, σ_c)`
the point of contact; `V_a` and `V_b` as printed, with any `ρ₀ ≥ r₀ + ∫ φ'²`. For all `T` large, `Φ_a = Φ₁(ρ) + Φ₂(σ)` on `U_a = Ψ(V_a)` and `Φ_b` on `U_b = Ψ(V_b)`
are globally hyperbolic developments of the same data, their domains are connected, and they differ at a point of `U_a ∩ U_b`. -/
theorem ers_theorem_3_45_construction {a : ℝ} (ha : 1 < a) (hc : 0 < c) {p : ℝ × ℝ} (hp : IsContact (gaussProfile a) (bumpRadius a) p) {ρ₀ : ℝ}
    (hρ₀ : bumpRadius a + (∫ s, deriv (gaussProfile a) s ^ 2) ≤ ρ₀) : ∃ T₀ : ℝ, ∀ T > T₀,
      ∃ (D : WaveData (biForm c) ℝ ℝ) (Ua Ub : Opens (ℝ × ℝ)), D.surface = {x | x.1 = -T} ∧
        (Ua : Set (ℝ × ℝ)) = hodographPt (gaussProfile a) (gaussProfile a) '' regionA (gaussProfile a) (bumpRadius a) p ρ₀ ∧
        (Ub : Set (ℝ × ℝ)) = hodographPt (gaussProfile a) (gaussProfile a) '' regionB (gaussProfile a) (bumpRadius a) p ∧
        IsConnected (Ua : Set (ℝ × ℝ)) ∧ IsConnected (Ub : Set (ℝ × ℝ)) ∧
        D.IsGHD (fun _ _ ↦ 0) Ua (hodographSolution (gaussProfile a) (gaussProfile a) ((isBump_gaussProfile ha).openA p ρ₀)) ∧
        D.IsGHD (fun _ _ ↦ 0) Ub (hodographSolution (gaussProfile a) (gaussProfile a) ((isBump_gaussProfile ha).openB p)) ∧
        ∃ x ∈ Ua ⊓ Ub, hodographSolution (gaussProfile a) (gaussProfile a) ((isBump_gaussProfile ha).openA p ρ₀) x ≠
          hodographSolution (gaussProfile a) (gaussProfile a) ((isBump_gaussProfile ha).openB p) x := by
  have h := isBump_gaussProfile ha
  have hm := strictMono_gaussProfile (one_pos.trans ha)
  refine ⟨max ρ₀ (max (bumpRadius a) ((∫ s, deriv (gaussProfile a) s ^ 2) - eta (gaussProfile a) p)), fun T hT ↦ ?_⟩
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hT
  obtain ⟨h3, h4⟩ := max_lt_iff.1 h2
  exact IsGHDRegion.exists_two_developments_ne h.profile hm hm (h.isGHDRegion_regionA hp hρ₀ h1) (h.isGHDRegion_regionB hp h3 h4) hc
    (h.exists_crossing hp ρ₀)

/-- **The construction moved to `{x⁰ = 0}`**: the profiles `φ(· + T)`, `φ(· - T)` give `Ψ` translated by `T` in `x⁰`, and the regions are translated in the plane
`(ρ, σ)`. -/
theorem ers_theorem_3_45_construction_zero {a : ℝ} (ha : 1 < a) (hc : 0 < c) {p : ℝ × ℝ} (hp : IsContact (gaussProfile a) (bumpRadius a) p) {ρ₀ : ℝ}
    (hρ₀ : bumpRadius a + (∫ s, deriv (gaussProfile a) s ^ 2) ≤ ρ₀) : ∃ T₀ : ℝ, ∀ T > T₀,
      ∃ (D : WaveData (biForm c) ℝ ℝ) (Ua Ub : Opens (ℝ × ℝ)), D.surface = {x | x.1 = 0} ∧
        (Ua : Set (ℝ × ℝ)) = (fun x ↦ x + (T, 0)) '' (hodographPt (gaussProfile a) (gaussProfile a) '' regionA (gaussProfile a) (bumpRadius a) p ρ₀) ∧
        (Ub : Set (ℝ × ℝ)) = (fun x ↦ x + (T, 0)) '' (hodographPt (gaussProfile a) (gaussProfile a) '' regionB (gaussProfile a) (bumpRadius a) p) ∧
        IsConnected (Ua : Set (ℝ × ℝ)) ∧ IsConnected (Ub : Set (ℝ × ℝ)) ∧
        D.IsGHD (fun _ _ ↦ 0) Ua (hodographSolution (fun x ↦ gaussProfile a (x + T)) (fun x ↦ gaussProfile a (x + -T))
          (shiftRegion T ((isBump_gaussProfile ha).openA p ρ₀))) ∧
        D.IsGHD (fun _ _ ↦ 0) Ub (hodographSolution (fun x ↦ gaussProfile a (x + T)) (fun x ↦ gaussProfile a (x + -T))
          (shiftRegion T ((isBump_gaussProfile ha).openB p))) ∧
        ∃ x ∈ Ua ⊓ Ub, hodographSolution (fun x ↦ gaussProfile a (x + T)) (fun x ↦ gaussProfile a (x + -T))
            (shiftRegion T ((isBump_gaussProfile ha).openA p ρ₀)) x ≠
          hodographSolution (fun x ↦ gaussProfile a (x + T)) (fun x ↦ gaussProfile a (x + -T)) (shiftRegion T ((isBump_gaussProfile ha).openB p)) x := by
  have h := isBump_gaussProfile ha
  have hm := strictMono_gaussProfile (one_pos.trans ha)
  refine ⟨max ρ₀ (max (bumpRadius a) ((∫ s, deriv (gaussProfile a) s ^ 2) - eta (gaussProfile a) p)), fun T hT ↦ ?_⟩
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hT
  obtain ⟨h3, h4⟩ := max_lt_iff.1 h2
  obtain ⟨D, Ua, Ub, k1, k2, k3, k4⟩ := IsGHDRegion.exists_two_developments_ne (h.profile.shift T) (hm.comp fun _ _ h ↦ add_lt_add_left h T)
    (hm.comp fun _ _ h ↦ add_lt_add_left h (-T)) (h.isGHDRegion_regionA hp hρ₀ h1).shift (h.isGHDRegion_regionB hp h3 h4).shift hc
    (exists_crossing_shift T (Va := h.openA p ρ₀) (Vb := h.openB p) (h.exists_crossing hp ρ₀))
  have key : ∀ V : Opens (ℝ × ℝ), hodographPt (fun x ↦ gaussProfile a (x + T)) (fun x ↦ gaussProfile a (x + -T)) '' (shiftRegion T V) =
      (fun x ↦ x + (T, 0)) '' (hodographPt (gaussProfile a) (gaussProfile a) '' V) := fun V ↦ by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, ⟨_, hq, rfl⟩, (hodographPt_shift _ _ T q).symm⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      have e : ((q.1 - T + T, q.2 + T + -T) : ℝ × ℝ) = q := by ext <;> simp
      refine ⟨(q.1 - T, q.2 + T), ?_, ?_⟩
      · change (q.1 - T + T, q.2 + T + -T) ∈ V; rwa [e]
      · rw [hodographPt_shift]; simp only [e]
  exact ⟨D, Ua, Ub, k1, k2.trans (key _), k3.trans (key _), k4⟩

/-! ### The theorem -/

/-- **ERS Theorem 3.45** (`ghd_02_19.tex:560–562`): for the Born–Infeld equation (3.40) there are two globally hyperbolic developments `(U_a, Φ_a)` and `(U_b, Φ_b)` of the
same initial data on `{x⁰ = 0}`, on connected domains, and a point `x ∈ U_a ∩ U_b` with `Φ_a(x) ≠ Φ_b(x)`. -/
theorem ers_theorem_3_45 : ∃ (D : WaveData (biForm 1) ℝ ℝ) (Ua Ub : Opens (ℝ × ℝ)) (Φa Φb : ℝ × ℝ → ℝ), D.surface = {x | x.1 = 0} ∧
    IsConnected (Ua : Set (ℝ × ℝ)) ∧ IsConnected (Ub : Set (ℝ × ℝ)) ∧
    D.IsGHD (fun _ _ ↦ 0) Ua Φa ∧ D.IsGHD (fun _ _ ↦ 0) Ub Φb ∧ ∃ x ∈ Ua ⊓ Ub, Φa x ≠ Φb x := by
  obtain ⟨p, hp, -⟩ := (isBump_gaussProfile one_lt_two).exists_isContact
  obtain ⟨T₀, h⟩ := ers_theorem_3_45_construction_zero one_lt_two (c := 1) one_pos hp le_rfl
  obtain ⟨D, Ua, Ub, h1, -, -, h⟩ := h (T₀ + 1) (lt_add_one _)
  exact ⟨D, Ua, Ub, _, _, h1, h⟩

/-- **The remark after Theorem 3.45** (`ghd_02_19.tex:728–730`): the two developments constructed in its proof are smooth, `C^∞` on their domains, and so are their
common data; they differ all the same. For every `a > 1`, every `c > 0`, `ρ₀` and `T` large, on `{x⁰ = -T}`. -/
theorem ers_remark_smooth {a : ℝ} (ha : 1 < a) (hc : 0 < c) {p : ℝ × ℝ} (hp : IsContact (gaussProfile a) (bumpRadius a) p) {ρ₀ : ℝ}
    (hρ₀ : bumpRadius a + (∫ s, deriv (gaussProfile a) s ^ 2) ≤ ρ₀) : ∃ T₀ : ℝ, ∀ T > T₀,
      ∃ (D : WaveData (biForm c) ℝ ℝ) (Ua Ub : Opens (ℝ × ℝ)), D.surface = {x | x.1 = -T} ∧
        (Ua : Set (ℝ × ℝ)) = hodographPt (gaussProfile a) (gaussProfile a) '' regionA (gaussProfile a) (bumpRadius a) p ρ₀ ∧
        (Ub : Set (ℝ × ℝ)) = hodographPt (gaussProfile a) (gaussProfile a) '' regionB (gaussProfile a) (bumpRadius a) p ∧
        IsConnected (Ua : Set (ℝ × ℝ)) ∧ IsConnected (Ub : Set (ℝ × ℝ)) ∧
        (D.IsGHD (fun _ _ ↦ 0) Ua (hodographSolution (gaussProfile a) (gaussProfile a) ((isBump_gaussProfile ha).openA p ρ₀)) ∧
          ContDiffOn ℝ ∞ (hodographSolution (gaussProfile a) (gaussProfile a) ((isBump_gaussProfile ha).openA p ρ₀)) Ua) ∧
        (D.IsGHD (fun _ _ ↦ 0) Ub (hodographSolution (gaussProfile a) (gaussProfile a) ((isBump_gaussProfile ha).openB p)) ∧
          ContDiffOn ℝ ∞ (hodographSolution (gaussProfile a) (gaussProfile a) ((isBump_gaussProfile ha).openB p)) Ub) ∧
        ContDiff ℝ ∞ D.val ∧ ContDiff ℝ ∞ D.form ∧
        ∃ x ∈ Ua ⊓ Ub, hodographSolution (gaussProfile a) (gaussProfile a) ((isBump_gaussProfile ha).openA p ρ₀) x ≠
          hodographSolution (gaussProfile a) (gaussProfile a) ((isBump_gaussProfile ha).openB p) x := by
  obtain ⟨T₀, h⟩ := ers_theorem_3_45_construction ha hc hp hρ₀
  refine ⟨T₀, fun T hT ↦ ?_⟩
  obtain ⟨D, Ua, Ub, h1, h2, h3, ca, cb, h4, h5, h6⟩ := h T hT
  exact ⟨D, Ua, Ub, h1, h2, h3, ca, cb, ⟨h4, h4.1.1.contDiffOn⟩, ⟨h5, h5.1.1.contDiffOn⟩, contMDiff_iff_contDiff.1 D.contMDiff_val,
    contMDiff_iff_contDiff.1 D.contMDiff_form, h6⟩

/-- **Theorem 3.45 with the equation (3.40) written out** (`ghd_02_19.tex:440–442`) and smooth functions: on each domain `Φ` is `C^∞`, satisfies
`-(1 + Φ_x²) Φ_tt + 2 Φ_t Φ_x Φ_tx + (1 - Φ_t²) Φ_xx = 0`, `t = x⁰`, `x = x¹`, and is hyperbolic, `1 - Φ_t² + Φ_x² > 0`; the two functions and their differentials agree
on `{x⁰ = 0}`. -/
theorem ers_theorem_3_45_expanded : ∃ (D : WaveData (biForm 1) ℝ ℝ) (Ua Ub : Opens (ℝ × ℝ)) (Φa Φb : ℝ × ℝ → ℝ),
    D.IsGHD (fun _ _ ↦ 0) Ua Φa ∧ D.IsGHD (fun _ _ ↦ 0) Ub Φb ∧ (∃ x ∈ Ua ⊓ Ub, Φa x ≠ Φb x) ∧
    {x : ℝ × ℝ | x.1 = 0} ⊆ (Ua ⊓ Ub : Opens (ℝ × ℝ)) ∧ (∀ x : ℝ × ℝ, x.1 = 0 → Φa x = Φb x ∧ fderiv ℝ Φa x = fderiv ℝ Φb x) ∧
    ∀ q ∈ ({(Ua, Φa), (Ub, Φb)} : Set (Opens (ℝ × ℝ) × (ℝ × ℝ → ℝ))), ContDiffOn ℝ ∞ q.2 q.1 ∧
      ∀ x ∈ q.1, 0 < 1 - fderiv ℝ q.2 x (1, 0) ^ 2 + fderiv ℝ q.2 x (0, 1) ^ 2 ∧
        -(1 + fderiv ℝ q.2 x (0, 1) ^ 2) * fderiv ℝ (fderiv ℝ q.2) x (1, 0) (1, 0) +
          2 * fderiv ℝ q.2 x (1, 0) * fderiv ℝ q.2 x (0, 1) * fderiv ℝ (fderiv ℝ q.2) x (1, 0) (0, 1) +
          (1 - fderiv ℝ q.2 x (1, 0) ^ 2) * fderiv ℝ (fderiv ℝ q.2) x (0, 1) (0, 1) = 0 := by
  obtain ⟨D, Ua, Ub, Φa, Φb, hS, -, -, ha, hb, hx⟩ := ers_theorem_3_45
  refine ⟨D, Ua, Ub, Φa, Φb, ha, hb, hx, fun x h ↦ ?_, fun x h ↦ ?_, ?_⟩
  · rw [← hS] at h; exact ⟨ha.2.1 h, hb.2.1 h⟩
  · have h : x ∈ D.surface := by rw [hS]; exact h
    have h1 := ha.2.1 h
    have h2 := hb.2.1 h
    obtain ⟨s, rfl⟩ := h
    have h3 := ha.1.2 s h1
    have h4 := hb.1.2 s h2
    exact ⟨h3.1.trans h4.1.symm, h3.2.trans h4.2.symm⟩
  · have key : ∀ {U : Opens (ℝ × ℝ)} {Φ}, D.IsGHD (fun _ _ ↦ 0) U Φ → _ := fun h ↦ (isSolution_biForm_iff_expanded one_ne_zero).1 h.1.1
    rintro q (rfl | rfl)
    · exact ⟨(key ha).1, fun x hx ↦ ⟨(key ha).2.1 x hx, (key ha).2.2 x hx⟩⟩
    · exact ⟨(key hb).1, fun x hx ↦ ⟨(key hb).2.1 x hx, (key hb).2.2 x hx⟩⟩

/-- **The overlap of the two developments of Theorem 3.45 is not connected** (`ghd_02_19.tex:531`; by Corollary 4.68, `:921`, which gives it for any two developments of the
same data that differ). Both have `curve_nested` in Minkowski's causality, so `curve_nested` does not give uniqueness. -/
theorem ers_theorem_3_45_not_isConnected : ∃ (D : WaveData (biForm 1) ℝ ℝ) (Ua Ub : Opens (ℝ × ℝ)) (Φa Φb : ℝ × ℝ → ℝ), D.surface = {x | x.1 = 0} ∧
    D.IsGHD (fun _ _ ↦ 0) Ua Φa ∧ D.IsGHD (fun _ _ ↦ 0) Ub Φb ∧ (∃ x ∈ Ua ⊓ Ub, Φa x ≠ Φb x) ∧ ¬ IsConnected ((Ua ⊓ Ub : Opens (ℝ × ℝ)) : Set (ℝ × ℝ)) ∧
    ∀ q ∈ ({(Ua, Φa), (Ub, Φb)} : Set (Opens (ℝ × ℝ) × (ℝ × ℝ → ℝ))), ∃ (h : IsHyperbolicOn (biForm 1) q.2 q.1) (σ : TimeOrientation (metric h)),
      σ.causality.GloballyHyperbolic ∧ σ.ambientCausality.IsCauchySurfaceOn q.1 D.surface ∧ IsPreconnected (q.1 : Set (ℝ × ℝ)) ∧
      Causal.Causality.CurveNestedOn σ.ambientCausality (minkowskiTime ℝ).causality q.1 := by
  obtain ⟨D, Ua, Ub, Φa, Φb, hS, -, -, ha, hb, hx⟩ := ers_theorem_3_45
  refine ⟨D, Ua, Ub, Φa, Φb, hS, ha, hb, hx, WaveData.ers_corollary_4_68 (contDiff_biForm 1 ∞) contDiff_const ha hb hx, ?_⟩
  rintro q (rfl | rfl)
  · obtain ⟨h, σ, -, h1, -, h2, h3, h4⟩ := isGHD_facts one_pos ha
    exact ⟨h, σ, h1, h2, h3, h4⟩
  · obtain ⟨h, σ, -, h1, -, h2, h3, h4⟩ := isGHD_facts one_pos hb
    exact ⟨h, σ, h1, h2, h3, h4⟩

end BornInfeld

end Quasilinear

end Lorentz
