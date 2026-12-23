import Lorentz.BornInfeldMghds.Zorn
import Lorentz.BornInfeldMghds.Regions

/-!
# Maximal globally hyperbolic developments that contain those of ERS 1802.03020, Theorem 3.45, and infinitely many of them

Programme target T-loc-born-infeld-mghds (`programme/roadmap.toml`; layer 3, model `quasilinear`).
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`. Certified:

* **`ersrem:note_two_ghds_constructed`** — Remark 3.56, `:731–733`: `Lorentz.Quasilinear.BornInfeld.ers_remark_mghds`.

> We note that the two GHDs constructed in the proof of Theorem \ref{ThmNonUniqueness} are not maximal. However, an application of  Zorn's Lemma (!) to the set of
> globally hyperbolic extensions of $\Phi_a : U_a \to \R$ shows that there exists a MGHD which contains $\Phi_a : U_a \to \R$. In the same way one shows the
> existence of a MGHD which contains $\Phi_b : U_b \to \R$. These two MGHDs are clearly distinct. In fact one can even show that there are infinitely many distinct
> MGHDs of the constructed initial data. We leave the details to the reader.
> (Remark after Theorem 3.45, `:731–733`)

* `MaximalFacts D Ua Φa Ub Φb`: the assertions of the remark for two developments of the data `D`, one field for each.
* `ers_remark_mghds`: **the remark, for the developments constructed in the proof**: `φ' = a e^{-x²}`, every `a > 1`, `V_a` and `V_b` as printed, data on `{x⁰ = -T}`, every `T` large.
* `ers_remark_mghds_zero`: the same moved to `{x⁰ = 0}`, the hypersurface of the theorem.
* `IsGHDRegion.lt_of_lt`: a larger region gives an extension. One datum for all the regions: `IsGHDRegion.exists_developments` (`Lorentz.BornInfeldGHDs.Development`).

## Hypothesis checklist

| paper | here |
|---|---|
| the two GHDs constructed in the proof of Theorem 3.45 | ✓ those of `ers_theorem_3_45_construction`, and moved to `{x⁰ = 0}` those of `ers_theorem_3_45_construction_zero` |
| MGHD | ✓ `WaveData.IsMaximalGHD`: a GHD such that no GHD of the same data has a strictly larger domain (`:1094`); « not extendible » (`:117`) is equivalent, `isMaximalGHD_iff_not_extendible` |
| « not maximal » | ✓ in both senses: a GHD on a strictly larger domain is given that is equal to `Φ_a` on `U_a` |
| « contains » | ✓ a larger domain, the same function on the smaller one |
| « these two MGHDs are clearly distinct » | ✓ any MGHD that contains `Φ_a` and any one that contains `Φ_b` take different values at a common point |
| « infinitely many distinct MGHDs » | ✓ a sequence, two by two different at a common point, with different domains |

## SCOPE (disclosed)

* **Zorn's lemma** is used for the existence of the maximal developments (`WaveData.IsGHD.exists_isMaximalGHD`), as in the paper. None is exhibited.
* The infinite family is not constructed in the paper. The remark leaves it to the reader; the introduction (`:258`) says that the discontinuity may be placed at any point between two
  points `A` and `B`, which gives infinitely many solutions, without a construction. The family here is made of globally hyperbolic developments that differ two by two at a common point (`IsBump.exists_family`); a maximal one is then taken above
  each. It is countable. No statement is made on the set of all maximal developments, except that the set of their domains is infinite.
* The domains are connected (`:100`), for the developments given and for the maximal ones.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter MeasureTheory Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

namespace BornInfeld

variable {Φ₁ Φ₂ : ℝ → ℝ} {c t : ℝ}

/-! ### The developments of the regions -/

/-- **A strictly larger region gives a strict extension.** -/
theorem IsGHDRegion.lt_of_lt {V V' U U' : Opens (ℝ × ℝ)} (hV' : IsGHDRegion Φ₁ Φ₂ t V') (hlt : V < V')
    (hU : (U : Set (ℝ × ℝ)) = hodographPt Φ₁ Φ₂ '' V) (hU' : (U' : Set (ℝ × ℝ)) = hodographPt Φ₁ Φ₂ '' V') :
    U < U' ∧ EqOn (hodographSolution Φ₁ Φ₂ V') (hodographSolution Φ₁ Φ₂ V) U := by
  have e : ∀ {V : Opens (ℝ × ℝ)}, InjOn (hodograph Φ₁ Φ₂) V → ∀ p ∈ V, hodographSolution Φ₁ Φ₂ V (hodographPt Φ₁ Φ₂ p) = Φ₁ p.1 + Φ₂ p.2 := fun {V} hi p hp ↦ by
    have h1 : nullCoord (hodographPt Φ₁ Φ₂ p) = hodograph Φ₁ Φ₂ p := nullCoord.apply_symm_apply _
    have h2 : Function.invFunOn (hodograph Φ₁ Φ₂) V (hodograph Φ₁ Φ₂ p) = p := hi.leftInvOn_invFunOn hp
    rw [hodographSolution, h1, h2]
  have hsub : (V : Set (ℝ × ℝ)) ⊆ V' := hlt.le
  refine ⟨lt_of_le_of_ne (fun x hx ↦ ?_) fun he ↦ hlt.not_ge fun p hp ↦ ?_, fun x hx ↦ ?_⟩
  · change x ∈ (U' : Set (ℝ × ℝ)); rw [hU']
    exact image_mono hsub (hU ▸ hx)
  · have h1 : hodographPt Φ₁ Φ₂ p ∈ (U : Set (ℝ × ℝ)) := by rw [he, hU']; exact mem_image_of_mem _ hp
    rw [hU] at h1
    obtain ⟨q, hq, hqp⟩ := h1
    rw [← hV'.injOn (hsub hq) hp (nullCoord.symm.injective hqp)]; exact hq
  · rw [hU] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    rw [e hV'.injOn p (hsub hp), e (hV'.injOn.mono hsub) p hp]

/-- `{x⁰ = t}` is acausal for Minkowski's metric. -/
theorem isAcausal_slice (t : ℝ) : (minkowskiTime ℝ).causality.IsAcausal {x : ℝ × ℝ | x.1 = t} := fun x hx y hy h ↦ by
  rcases minkowskiTime_eq_or_fst_lt h with h1 | h1
  · exact h1
  · exact absurd ((show x.1 = t from hx).trans (show y.1 = t from hy).symm) h1.ne

/-! ### The remark -/

/-- **The assertions of the remark** (`ghd_02_19.tex:731–733`), for two globally hyperbolic developments `(U_a, Φ_a)`, `(U_b, Φ_b)` of the data `D` for the Born–Infeld equation. -/
structure MaximalFacts (D : WaveData (biForm c) ℝ ℝ) (Ua : Opens (ℝ × ℝ)) (Φa : ℝ × ℝ → ℝ) (Ub : Opens (ℝ × ℝ)) (Φb : ℝ × ℝ → ℝ) : Prop where
  /-- `Φ_a` is not maximal: a GHD on a strictly larger domain extends it. -/
  extendible_a : ¬ D.IsMaximalGHD (fun _ _ ↦ 0) Ua Φa ∧
    ∃ (U : Opens (ℝ × ℝ)) (Φ : ℝ × ℝ → ℝ), IsConnected (U : Set (ℝ × ℝ)) ∧ D.IsGHD (fun _ _ ↦ 0) U Φ ∧ Ua < U ∧ EqOn Φ Φa Ua
  /-- `Φ_b` is not maximal. -/
  extendible_b : ¬ D.IsMaximalGHD (fun _ _ ↦ 0) Ub Φb ∧
    ∃ (U : Opens (ℝ × ℝ)) (Φ : ℝ × ℝ → ℝ), IsConnected (U : Set (ℝ × ℝ)) ∧ D.IsGHD (fun _ _ ↦ 0) U Φ ∧ Ub < U ∧ EqOn Φ Φb Ub
  /-- A MGHD contains `Φ_a`. -/
  exists_maximal_a : ∃ (W : Opens (ℝ × ℝ)) (w : ℝ × ℝ → ℝ), IsConnected (W : Set (ℝ × ℝ)) ∧ D.IsMaximalGHD (fun _ _ ↦ 0) W w ∧ Ua ≤ W ∧ EqOn w Φa Ua
  /-- A MGHD contains `Φ_b`. -/
  exists_maximal_b : ∃ (W : Opens (ℝ × ℝ)) (w : ℝ × ℝ → ℝ), IsConnected (W : Set (ℝ × ℝ)) ∧ D.IsMaximalGHD (fun _ _ ↦ 0) W w ∧ Ub ≤ W ∧ EqOn w Φb Ub
  /-- A MGHD that contains `Φ_a` and one that contains `Φ_b` are distinct: their domains are different, and they differ at a common point. -/
  distinct : ∀ W w W' w', D.IsMaximalGHD (fun _ _ ↦ 0) W w → Ua ≤ W → EqOn w Φa Ua → D.IsMaximalGHD (fun _ _ ↦ 0) W' w' → Ub ≤ W' → EqOn w' Φb Ub →
    W ≠ W' ∧ ∃ x ∈ W ⊓ W', w x ≠ w' x
  /-- There are infinitely many distinct MGHDs of the data: a sequence of them, two by two with different domains and different at a common point. -/
  infinitely_many : ∃ (W : ℕ → Opens (ℝ × ℝ)) (w : ℕ → ℝ × ℝ → ℝ), (∀ n, IsConnected (W n : Set (ℝ × ℝ)) ∧ D.IsMaximalGHD (fun _ _ ↦ 0) (W n) (w n)) ∧
    Pairwise fun n m ↦ W n ≠ W m ∧ ∃ x ∈ W n ⊓ W m, w n x ≠ w m x

/-- In particular the set of the domains of the MGHDs is infinite. -/
theorem MaximalFacts.infinite {D : WaveData (biForm c) ℝ ℝ} {Ua Ub : Opens (ℝ × ℝ)} {Φa Φb : ℝ × ℝ → ℝ} (h : MaximalFacts D Ua Φa Ub Φb) :
    {W | ∃ w, D.IsMaximalGHD (fun _ _ ↦ 0) W w}.Infinite := by
  obtain ⟨W, w, h1, h2⟩ := h.infinitely_many
  exact infinite_of_injective_forall_mem (f := W) (fun n m e ↦ by_contra fun hne ↦ (h2 hne).1 e) fun n ↦ ⟨w n, (h1 n).2⟩

/-- **The remark from the regions**: two regions with a crossing, each contained in a strictly larger one, and a sequence of regions, two by two with a crossing. -/
theorem IsGHDRegion.exists_maximalFacts (h : IsProfile Φ₁ Φ₂) (m₁ : StrictMono Φ₁) (m₂ : StrictMono Φ₂) (hc : 0 < c) {Va Vb : Opens (ℝ × ℝ)}
    (ha : IsGHDRegion Φ₁ Φ₂ t Va) (hb : IsGHDRegion Φ₁ Φ₂ t Vb) (ha' : ∃ V, IsGHDRegion Φ₁ Φ₂ t V ∧ Va < V) (hb' : ∃ V, IsGHDRegion Φ₁ Φ₂ t V ∧ Vb < V)
    (hx : ∃ p ∈ Va, ∃ q ∈ Vb, p ≠ q ∧ hodograph Φ₁ Φ₂ p = hodograph Φ₁ Φ₂ q)
    (hfam : ∃ V : ℕ → Opens (ℝ × ℝ), (∀ n, IsGHDRegion Φ₁ Φ₂ t (V n)) ∧ ∀ n m, n < m → ∃ p ∈ V m, ∃ q ∈ V n, p ≠ q ∧ hodograph Φ₁ Φ₂ p = hodograph Φ₁ Φ₂ q) :
    ∃ (D : WaveData (biForm c) ℝ ℝ) (Ua Ub : Opens (ℝ × ℝ)), D.surface = {x | x.1 = t} ∧
      (Ua : Set (ℝ × ℝ)) = hodographPt Φ₁ Φ₂ '' Va ∧ (Ub : Set (ℝ × ℝ)) = hodographPt Φ₁ Φ₂ '' Vb ∧
      IsConnected (Ua : Set (ℝ × ℝ)) ∧ IsConnected (Ub : Set (ℝ × ℝ)) ∧
      D.IsGHD (fun _ _ ↦ 0) Ua (hodographSolution Φ₁ Φ₂ Va) ∧ D.IsGHD (fun _ _ ↦ 0) Ub (hodographSolution Φ₁ Φ₂ Vb) ∧
      (∃ x ∈ Ua ⊓ Ub, hodographSolution Φ₁ Φ₂ Va x ≠ hodographSolution Φ₁ Φ₂ Vb x) ∧
      MaximalFacts D Ua (hodographSolution Φ₁ Φ₂ Va) Ub (hodographSolution Φ₁ Φ₂ Vb) := by
  have hsub := biForm_isSubluminal hc
  have hg := contDiff_biForm c ∞
  have hF : ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × ℝ) →L[ℝ] ℝ) ↦ (fun (_ : ℝ) (_ : (ℝ × ℝ) →L[ℝ] ℝ) ↦ (0 : ℝ)) p.1 p.2) := contDiff_const
  obtain ⟨D, hS, H⟩ := ha.exists_developments h hc
  have hac : (minkowskiTime ℝ).causality.IsAcausal D.surface := by rw [hS]; exact isAcausal_slice t
  -- a crossing gives a point where the solutions differ
  have hdiff : ∀ {V V' U U' : Opens (ℝ × ℝ)}, IsGHDRegion Φ₁ Φ₂ t V → IsGHDRegion Φ₁ Φ₂ t V' → (U : Set (ℝ × ℝ)) = hodographPt Φ₁ Φ₂ '' V →
      (U' : Set (ℝ × ℝ)) = hodographPt Φ₁ Φ₂ '' V' → (∃ p ∈ V, ∃ q ∈ V', p ≠ q ∧ hodograph Φ₁ Φ₂ p = hodograph Φ₁ Φ₂ q) →
      ∃ x ∈ U ⊓ U', hodographSolution Φ₁ Φ₂ V x ≠ hodographSolution Φ₁ Φ₂ V' x := by
    rintro V V' U U' hV hV' hU hU' ⟨p, hp, q, hq, hpq, he⟩
    refine ⟨hodographPt Φ₁ Φ₂ p, ⟨?_, ?_⟩, hodographSolution_ne h m₁ m₂ hV.injOn hV'.injOn hp hq hpq he⟩
    · rw [hU]; exact mem_image_of_mem _ hp
    · rw [hU', show hodographPt Φ₁ Φ₂ p = hodographPt Φ₁ Φ₂ q from congrArg nullCoord.symm he]; exact mem_image_of_mem _ hq
  -- a maximal development above a development
  have hmax : ∀ {U : Opens (ℝ × ℝ)} {Φ : ℝ × ℝ → ℝ}, IsConnected (U : Set (ℝ × ℝ)) → D.IsGHD (fun _ _ ↦ 0) U Φ →
      ∃ (W : Opens (ℝ × ℝ)) (w : ℝ × ℝ → ℝ), IsConnected (W : Set (ℝ × ℝ)) ∧ D.IsMaximalGHD (fun _ _ ↦ 0) W w ∧ U ≤ W ∧ EqOn w Φ U := fun hU hD ↦ by
    obtain ⟨W, w, h1, h2, h3⟩ := hD.exists_isMaximalGHD hsub hg hF hac
    exact ⟨W, w, ⟨hU.nonempty.mono h2, h1.1.isPreconnected_domain hg⟩, h1, h2, h3⟩
  -- maximal developments above two developments that differ
  have hdist : ∀ {U U' : Opens (ℝ × ℝ)} {Φ Φ' : ℝ × ℝ → ℝ}, (∃ x ∈ U ⊓ U', Φ x ≠ Φ' x) → ∀ W w W' w', D.IsMaximalGHD (fun _ _ ↦ 0) W w → U ≤ W → EqOn w Φ U →
      D.IsMaximalGHD (fun _ _ ↦ 0) W' w' → U' ≤ W' → EqOn w' Φ' U' → W ≠ W' ∧ ∃ x ∈ W ⊓ W', w x ≠ w' x := by
    rintro U U' Φ Φ' ⟨x, hx, hne⟩ W w W' w' h1 h2 h3 h1' h2' h3'
    have hx' : x ∈ W ⊓ W' := ⟨h2 hx.1, h2' hx.2⟩
    have hne' : w x ≠ w' x := by rwa [h3 hx.1, h3' hx.2]
    refine ⟨?_, x, hx', hne'⟩
    rintro rfl
    exact hne' (WaveData.ers_theorem_4_64 hg hF h1.1 h1'.1 (by rw [inf_idem]; exact h1.1.isPreconnected_domain hg) hx')
  -- a larger region gives an extension
  have hext : ∀ {V U : Opens (ℝ × ℝ)}, (U : Set (ℝ × ℝ)) = hodographPt Φ₁ Φ₂ '' V → (∃ V', IsGHDRegion Φ₁ Φ₂ t V' ∧ V < V') →
      ¬ D.IsMaximalGHD (fun _ _ ↦ 0) U (hodographSolution Φ₁ Φ₂ V) ∧
        ∃ (U' : Opens (ℝ × ℝ)) (Φ : ℝ × ℝ → ℝ), IsConnected (U' : Set (ℝ × ℝ)) ∧ D.IsGHD (fun _ _ ↦ 0) U' Φ ∧ U < U' ∧ EqOn Φ (hodographSolution Φ₁ Φ₂ V) U := by
    rintro V U hU ⟨V', hV', hlt⟩
    obtain ⟨U', h1, h2, h3⟩ := H V' hV'
    obtain ⟨h4, h5⟩ := hV'.lt_of_lt hlt hU h1
    exact ⟨fun hm ↦ hm.2 _ _ h3 h4, U', _, h2, h3, h4, h5⟩
  obtain ⟨Ua, a1, a2, a3⟩ := H Va ha
  obtain ⟨Ub, b1, b2, b3⟩ := H Vb hb
  have hab := hdiff ha hb a1 b1 hx
  refine ⟨D, Ua, Ub, hS, a1, b1, a2, b2, a3, b3, hab, hext a1 ha', hext b1 hb', hmax a2 a3, hmax b2 b3, hdist hab, ?_⟩
  -- the family
  obtain ⟨V, hV, hcross⟩ := hfam
  choose U u1 u2 u3 using fun n ↦ H (V n) (hV n)
  choose W w w1 w2 w3 w4 using fun n ↦ hmax (u2 n) (u3 n)
  have key : ∀ n m, n < m → W n ≠ W m ∧ ∃ x ∈ W n ⊓ W m, w n x ≠ w m x := fun n m hnm ↦ by
    obtain ⟨e, x, hx, hne⟩ := hdist (hdiff (hV m) (hV n) (u1 m) (u1 n) (hcross n m hnm)) _ _ _ _ (w2 m) (w3 m) (w4 m) (w2 n) (w3 n) (w4 n)
    exact ⟨e.symm, x, ⟨hx.2, hx.1⟩, hne.symm⟩
  refine ⟨W, w, fun n ↦ ⟨w1 n, w2 n⟩, fun n m hnm ↦ ?_⟩
  rcases lt_or_gt_of_ne hnm with h1 | h1
  · exact key n m h1
  · obtain ⟨e, x, hx, hne⟩ := key m n h1
    exact ⟨e.symm, x, ⟨hx.2, hx.1⟩, hne.symm⟩

/-- **The remark after Theorem 3.45, on maximal developments** (`ghd_02_19.tex:731–733`). For every `a > 1`, `c > 0`, `ρ₀ ≥ r₀ + ∫ φ'²` and `T` large, the two globally hyperbolic
developments `Φ_a` on `U_a = Ψ(V_a)` and `Φ_b` on `U_b = Ψ(V_b)` constructed in the proof of Theorem 3.45, of the same data on `{x⁰ = -T}`, are not maximal; each is contained in a maximal globally
hyperbolic development of the data, by Zorn's lemma; a maximal one that contains `Φ_a` and one that contains `Φ_b` are distinct; and the data have infinitely many distinct maximal
globally hyperbolic developments. -/
theorem ers_remark_mghds {a : ℝ} (ha : 1 < a) (hc : 0 < c) {p : ℝ × ℝ} (hp : IsContact (gaussProfile a) (bumpRadius a) p) {ρ₀ : ℝ}
    (hρ₀ : bumpRadius a + (∫ s, deriv (gaussProfile a) s ^ 2) ≤ ρ₀) : ∃ T₀ : ℝ, ∀ T > T₀,
      ∃ (D : WaveData (biForm c) ℝ ℝ) (Ua Ub : Opens (ℝ × ℝ)), D.surface = {x | x.1 = -T} ∧
        (Ua : Set (ℝ × ℝ)) = hodographPt (gaussProfile a) (gaussProfile a) '' regionA (gaussProfile a) (bumpRadius a) p ρ₀ ∧
        (Ub : Set (ℝ × ℝ)) = hodographPt (gaussProfile a) (gaussProfile a) '' regionB (gaussProfile a) (bumpRadius a) p ∧
        IsConnected (Ua : Set (ℝ × ℝ)) ∧ IsConnected (Ub : Set (ℝ × ℝ)) ∧
        D.IsGHD (fun _ _ ↦ 0) Ua (hodographSolution (gaussProfile a) (gaussProfile a) ((isBump_gaussProfile ha).openA p ρ₀)) ∧
        D.IsGHD (fun _ _ ↦ 0) Ub (hodographSolution (gaussProfile a) (gaussProfile a) ((isBump_gaussProfile ha).openB p)) ∧
        (∃ x ∈ Ua ⊓ Ub, hodographSolution (gaussProfile a) (gaussProfile a) ((isBump_gaussProfile ha).openA p ρ₀) x ≠
          hodographSolution (gaussProfile a) (gaussProfile a) ((isBump_gaussProfile ha).openB p) x) ∧
        MaximalFacts D Ua (hodographSolution (gaussProfile a) (gaussProfile a) ((isBump_gaussProfile ha).openA p ρ₀))
          Ub (hodographSolution (gaussProfile a) (gaussProfile a) ((isBump_gaussProfile ha).openB p)) := by
  have h := isBump_gaussProfile ha
  have hm := strictMono_gaussProfile (one_pos.trans ha)
  refine ⟨max ρ₀ (max (bumpRadius a) ((∫ s, deriv (gaussProfile a) s ^ 2) - eta (gaussProfile a) p)), fun T hT ↦ ?_⟩
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hT
  obtain ⟨h3, h4⟩ := max_lt_iff.1 h2
  exact IsGHDRegion.exists_maximalFacts h.profile hm hm hc (h.isGHDRegion_regionA hp hρ₀ h1) (h.isGHDRegion_regionB hp h3 h4) (h.exists_larger_regionA hp hρ₀ h1)
    (h.exists_larger_regionB hp hρ₀ h3 h4) (h.exists_crossing hp ρ₀) (h.exists_family hp hρ₀ h1)

theorem shiftRegion_lt (T : ℝ) {V V' : Opens (ℝ × ℝ)} (h : V < V') : shiftRegion T V < shiftRegion T V' := by
  refine lt_of_le_of_ne (fun p hp ↦ h.le hp) fun he ↦ h.not_ge fun p hp ↦ ?_
  have e : ((p.1 - T + T, p.2 + T + -T) : ℝ × ℝ) = p := by ext <;> simp
  have h1 : ((p.1 - T, p.2 + T) : ℝ × ℝ) ∈ shiftRegion T V' := by change (p.1 - T + T, p.2 + T + -T) ∈ V'; rwa [e]
  rw [← he] at h1
  have h2 : (p.1 - T + T, p.2 + T + -T) ∈ V := h1
  rwa [e] at h2

/-- **The remark with the data on `{x⁰ = 0}`**, as in Theorem 3.45: for the developments of `ers_theorem_3_45_construction_zero`, those of the proof translated by `T` in `x⁰`. -/
theorem ers_remark_mghds_zero {a : ℝ} (ha : 1 < a) (hc : 0 < c) {p : ℝ × ℝ} (hp : IsContact (gaussProfile a) (bumpRadius a) p) {ρ₀ : ℝ}
    (hρ₀ : bumpRadius a + (∫ s, deriv (gaussProfile a) s ^ 2) ≤ ρ₀) : ∃ T₀ : ℝ, ∀ T > T₀,
      ∃ (D : WaveData (biForm c) ℝ ℝ) (Ua Ub : Opens (ℝ × ℝ)), D.surface = {x | x.1 = 0} ∧
        (Ua : Set (ℝ × ℝ)) = hodographPt (fun x ↦ gaussProfile a (x + T)) (fun x ↦ gaussProfile a (x + -T)) '' shiftRegion T ((isBump_gaussProfile ha).openA p ρ₀) ∧
        (Ub : Set (ℝ × ℝ)) = hodographPt (fun x ↦ gaussProfile a (x + T)) (fun x ↦ gaussProfile a (x + -T)) '' shiftRegion T ((isBump_gaussProfile ha).openB p) ∧
        IsConnected (Ua : Set (ℝ × ℝ)) ∧ IsConnected (Ub : Set (ℝ × ℝ)) ∧
        D.IsGHD (fun _ _ ↦ 0) Ua (hodographSolution (fun x ↦ gaussProfile a (x + T)) (fun x ↦ gaussProfile a (x + -T))
          (shiftRegion T ((isBump_gaussProfile ha).openA p ρ₀))) ∧
        D.IsGHD (fun _ _ ↦ 0) Ub (hodographSolution (fun x ↦ gaussProfile a (x + T)) (fun x ↦ gaussProfile a (x + -T))
          (shiftRegion T ((isBump_gaussProfile ha).openB p))) ∧
        (∃ x ∈ Ua ⊓ Ub, hodographSolution (fun x ↦ gaussProfile a (x + T)) (fun x ↦ gaussProfile a (x + -T))
            (shiftRegion T ((isBump_gaussProfile ha).openA p ρ₀)) x ≠
          hodographSolution (fun x ↦ gaussProfile a (x + T)) (fun x ↦ gaussProfile a (x + -T)) (shiftRegion T ((isBump_gaussProfile ha).openB p)) x) ∧
        MaximalFacts D Ua (hodographSolution (fun x ↦ gaussProfile a (x + T)) (fun x ↦ gaussProfile a (x + -T))
            (shiftRegion T ((isBump_gaussProfile ha).openA p ρ₀)))
          Ub (hodographSolution (fun x ↦ gaussProfile a (x + T)) (fun x ↦ gaussProfile a (x + -T)) (shiftRegion T ((isBump_gaussProfile ha).openB p))) := by
  have h := isBump_gaussProfile ha
  have hm := strictMono_gaussProfile (one_pos.trans ha)
  refine ⟨max ρ₀ (max (bumpRadius a) ((∫ s, deriv (gaussProfile a) s ^ 2) - eta (gaussProfile a) p)), fun T hT ↦ ?_⟩
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hT
  obtain ⟨h3, h4⟩ := max_lt_iff.1 h2
  obtain ⟨Va', a1, a2⟩ := h.exists_larger_regionA hp hρ₀ h1
  obtain ⟨Vb', b1, b2⟩ := h.exists_larger_regionB hp hρ₀ h3 h4
  obtain ⟨V, v1, v2⟩ := h.exists_family hp hρ₀ h1
  exact IsGHDRegion.exists_maximalFacts (h.profile.shift T) (hm.comp fun _ _ h ↦ add_lt_add_left h T) (hm.comp fun _ _ h ↦ add_lt_add_left h (-T)) hc
    (h.isGHDRegion_regionA hp hρ₀ h1).shift (h.isGHDRegion_regionB hp h3 h4).shift ⟨_, a1.shift, shiftRegion_lt T a2⟩ ⟨_, b1.shift, shiftRegion_lt T b2⟩
    (exists_crossing_shift T (Va := h.openA p ρ₀) (Vb := h.openB p) (h.exists_crossing hp ρ₀))
    ⟨fun n ↦ shiftRegion T (V n), fun n ↦ (v1 n).shift, fun n m hnm ↦ exists_crossing_shift T (v2 n m hnm)⟩

end BornInfeld

end Quasilinear

end Lorentz
