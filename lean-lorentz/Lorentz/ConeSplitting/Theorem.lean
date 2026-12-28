import Lorentz.ConeSplitting.Level
import Lorentz.MetricCone

/-!
# The smooth splitting of a hyperbolic cone field (Bernard–Suhr, Corollary 1.8)

Programme target T-cone-smooth-splitting (`programme/roadmap.toml`; DEC-343), part 4. **No label is marked**: the source is not ledgered. Source: Bernard–Suhr, arXiv 1512.08410, Corollary 1.8 (p. 8).

* `IsConeSplitting P Ω R ψ`: `ψ : M → ℝ × N` is a diffeomorphism, `N = T⁻¹(0)`, whose first component `T` is a steep Cauchy time function of `P`, with Cauchy levels, and whose lines have their velocity in the open cone field `Ω`.
* **`ConePair.exists_smooth_splitting`**: closed cones nowhere empty and hyperbolic; `Ω` any open cone field that contains them.
* **`ConePair.exists_smooth_splitting_timelike`**: if the open cones of the pair are nowhere empty, the lines are timelike for the pair itself.
* `IsConeSplitting.isHyperbolic`: the converse, by the steep first component.
* **`TimeOrientation.exists_smooth_splitting`**: a time-oriented continuous Lorentzian metric whose cone field is hyperbolic.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

/-- **A smooth splitting of a cone pair `P`**: `R` is the hypersurface `N = T⁻¹(0)`, `T = R.f`, and `ψ` a diffeomorphism of `M` onto `ℝ × N` with

* `time`, `base`: `ψ(x) = (T(x), ·)`, and `ψ⁻¹(0, n) = n`;
* `steep`: `T` is smooth, with `dT > 0` and `|dρ| ≤ dT` on the closed cones of `P`, for some smooth proper `ρ`;
* `isCauchy`, `level`: `T` is a Cauchy time function of `P`, and each level is a Cauchy surface;
* `line`: the lines `t ↦ ψ⁻¹(t, n)` have their velocity in the open cone field `Ω`. -/
structure IsConeSplitting (P : Causal.ConePair E M) (Ω : Causal.OpenConeField E M) (R : RegularLevel E M K ∞) (ψ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, K)⟯ (ℝ × R.Carrier)) : Prop where
  carrier : range R.val = {x | R.f x = 0}
  time : ∀ x, (ψ x).1 = R.f x
  base : ∀ n, ψ.symm (0, n) = R.val n
  steep : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ R.f ∧ ∃ ρ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ ∧ IsProperMap ρ ∧ Causal.IsSteep P.causal ρ R.f
  isCauchy : P.causality.IsCauchyTimeFunction R.f
  level : ∀ s, P.causality.IsCauchySurface (R.f ⁻¹' {s})
  line : ∀ n t, Causal.vel E (fun s ↦ ψ.symm (s, n)) t ∈ Ω.carrier

variable [T2Space M] [SigmaCompactSpace M]

/-- **The splitting, with the open cones between the closed ones and a hyperbolic field.** `P` has nowhere empty closed cones; `C'` is hyperbolic and contains them and the nowhere empty open field `Ω`. -/
theorem exists_isConeSplitting (P : Causal.ConePair E M) (hne : ∀ x, (Causal.coneAt P.causal.carrier x).Nonempty) {C' : Causal.ClosedConeField E M} (hC' : C'.IsHyperbolic)
    (hPC : P.causal.carrier ⊆ C'.carrier) (Ω : Causal.OpenConeField E M) (hΩ : ∀ x, (Causal.coneAt Ω.carrier x).Nonempty) (hΩC : Ω.carrier ⊆ C'.carrier) (hK : finrank ℝ K + 1 = finrank ℝ E) :
    ∃ (R : RegularLevel E M K ∞) (ψ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, K)⟯ (ℝ × R.Carrier)), IsConeSplitting P Ω R ψ := by
  obtain ⟨ρ, T, hρ, hprop, hT, h⟩ := (Causal.ClosedConeField.isHyperbolic_iff_exists_isSteep (n := ∞) (by simp) le_rfl).1 hC'
  have h1 : (1 : ℕ∞ω) ≤ ∞ := by simp
  have hs : Causal.IsSteep P.causal ρ T := ⟨fun x v hv ↦ h.incAt x v (hPC hv), fun x v hv ↦ h.abs_dAt_le x v (hPC hv)⟩
  obtain ⟨V, hV, hVΩ⟩ := exists_unit_field hT Ω hΩ fun p hp ↦ h.incAt p.1 p.2 (hΩC hp)
  have hV0 : ∀ x, V x ≠ 0 := fun x hx ↦ by
    have h2 := (hVΩ x).2
    rw [hx] at h2
    exact zero_ne_one (α := ℝ) ((map_zero (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) T x : E →L[ℝ] ℝ)).symm.trans h2)
  obtain ⟨I, Φ, hΦ⟩ := exists_isMaximalFlow hV
  have hI := hΦ.eq_univ_of_proper hV hV0 (hρ.of_le h1) hprop fun x ↦ (h.abs_dAt_le x (V x) (hΩC (hVΩ x).1)).trans_eq (hVΩ x).2
  have hd : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) T x ≠ 0 := fun x ↦ hs.mfderiv_ne_zero (hne x)
  obtain ⟨ψ, h3, h4⟩ := exists_diffeomorph_of_flow (K := K) hΦ hV hV0 hI hT (fun x ↦ (hVΩ x).2) hK hd
  refine ⟨_, ψ, ⟨?_, h3, fun n ↦ by rw [h4, hΦ.zero], ⟨hT, ρ, hρ, hprop, hs⟩, hs.isCauchyTimeFunction (hT.of_le h1) (hρ.of_le h1) hprop hne,
    hs.isCauchySurface_level (hT.of_le h1) (hρ.of_le h1) hprop hne, fun n t ↦ ?_⟩⟩
  · rw [RegularLevel.range_val]
    exact Set.ext fun x ↦ ⟨fun hx ↦ hx.2, fun hx ↦ ⟨trivial, hx⟩⟩
  · set p := (zeroLevel hK hT hd).val n
    have h5 : (fun s ↦ ψ.symm (s, n)) = fun s ↦ Φ s p := funext fun s ↦ h4 s n
    have h6 : Causal.vel E (fun s ↦ Φ s p) t = ⟨Φ t p, V (Φ t p)⟩ := by
      have h7 := (((hΦ.line p).integral t (by rw [hI]; trivial)).hasMFDerivAt ((hΦ.line p).isOpen.mem_nhds (by rw [hI]; trivial))).mfderiv
      refine TotalSpace.ext rfl (heq_of_eq ?_)
      refine (congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) h7).trans ?_
      have key : ∀ v : E, ((1 : ℝ →L[ℝ] ℝ).smulRight v) 1 = v := fun v ↦ by simp
      exact key _
    rw [h5, h6]
    exact (hVΩ _).1

/-- **Bernard–Suhr, Corollary 1.8**: `C` a hyperbolic closed cone field, nowhere empty, on a smooth manifold: `M` is diffeomorphic to `ℝ × N`, the first component being a steep function, a Cauchy time function; `N` is one of its levels.
The lines may be taken in any open cone field that contains `C`. The statement is for the causality of any pair with these closed cones; the open cones of the pair may be empty (`ConePair.ofClosed`). -/
theorem _root_.Causal.ConePair.exists_smooth_splitting (P : Causal.ConePair E M) (hne : ∀ x, (Causal.coneAt P.causal.carrier x).Nonempty) (hP : P.causal.IsHyperbolic) (Ω : Causal.OpenConeField E M)
    (hΩ : P.causal.carrier ⊆ Ω.carrier) (hK : finrank ℝ K + 1 = finrank ℝ E) :
    ∃ (R : RegularLevel E M K ∞) (ψ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, K)⟯ (ℝ × R.Carrier)), IsConeSplitting P Ω R ψ := by
  obtain ⟨Ω', h1, h2⟩ := hP.exists_enlargement
  -- the intersection of the two enlargements
  let Ω'' : Causal.OpenConeField E M := ⟨Ω.carrier ∩ Ω'.carrier, fun x ↦ ⟨fun k v hk hv ↦ ⟨(Ω.isCone x).smul hk hv.1, (Ω'.isCone x).smul hk hv.2⟩,
    fun v w hv hw ↦ ⟨(Ω.isCone x).add hv.1 hw.1, (Ω'.isCone x).add hv.2 hw.2⟩⟩, Ω.isOpen.inter Ω'.isOpen⟩
  have h3 := Causal.ClosedConeField.subset_hull Ω'.carrier
  obtain ⟨R, ψ, h⟩ := exists_isConeSplitting (K := K) P hne h2 (h1.trans h3) Ω'' (fun x ↦ (hne x).mono fun _ hv ↦ ⟨hΩ hv, h1 hv⟩) (inter_subset_right.trans h3) hK
  exact ⟨R, ψ, { h with line := fun n t ↦ (h.line n t).1 }⟩

/-- **With timelike lines**, if the open cones of the pair are nowhere empty. -/
theorem _root_.Causal.ConePair.exists_smooth_splitting_timelike (P : Causal.ConePair E M) (hne : ∀ x, (Causal.coneAt P.timelike.carrier x).Nonempty) (hP : P.causal.IsHyperbolic)
    (hK : finrank ℝ K + 1 = finrank ℝ E) :
    ∃ (R : RegularLevel E M K ∞) (ψ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, K)⟯ (ℝ × R.Carrier)), IsConeSplitting P P.timelike R ψ :=
  exists_isConeSplitting P (fun x ↦ (hne x).mono fun _ hv ↦ P.subset hv) hP Subset.rfl P.timelike hne P.subset hK

/-- **The converse**: a pair with a splitting has hyperbolic closed cones, since the first component is steep for a proper function (`Causal.IsSteep.isHyperbolic`). The cones may be empty. -/
theorem IsConeSplitting.isHyperbolic {P : Causal.ConePair E M} {Ω : Causal.OpenConeField E M} {R : RegularLevel E M K ∞} {ψ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, K)⟯ (ℝ × R.Carrier)}
    (h : IsConeSplitting P Ω R ψ) : P.causal.IsHyperbolic := by
  obtain ⟨hT, ρ, hρ, hprop, hs⟩ := h.steep
  exact hs.isHyperbolic (hT.of_le (by simp)) (hρ.of_le (by simp)) hprop

omit [T2Space M] [SigmaCompactSpace M] in
/-- Along a line of a splitting `≪` for a pair whose open cones contain `Ω`. -/
theorem IsConeSplitting.lt {P Q : Causal.ConePair E M} {Ω : Causal.OpenConeField E M} {R : RegularLevel E M K ∞} {ψ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, K)⟯ (ℝ × R.Carrier)}
    (h : IsConeSplitting P Ω R ψ) (hQ : Ω.carrier ⊆ Q.timelike.carrier) (n : R.Carrier) {s t : ℝ} (hst : s < t) : Q.causality.lt ⊤ (ψ.symm (s, n)) (ψ.symm (t, n)) := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ fun s ↦ ψ.symm (s, n) := ψ.symm.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  exact Relation.TransGen.single ⟨_, s, t, ⟨hst, fun _ _ ↦ trivial, fun r _ ↦ (h1.of_le (by simp)) r, fun r _ ↦ hQ (h.line n r)⟩, rfl, rfl⟩

/-- **A time-oriented continuous Lorentzian metric whose cone field is hyperbolic splits smoothly**, with timelike lines, and `T` a Cauchy time function for the causality of the cones (`TimeOrientation.coneCausality`,
whose `≤` is by locally Lipschitz curves). The hypothesis says that this causality is globally hyperbolic (`Causal.ConePair.isHyperbolic_iff`); for a C² metric it is `τ.causality`. -/
theorem TimeOrientation.exists_smooth_splitting {g : Metric E M} (τ : TimeOrientation g) (hP : τ.conePair.causal.IsHyperbolic) (hK : finrank ℝ K + 1 = finrank ℝ E) :
    ∃ (R : RegularLevel E M K ∞) (ψ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, K)⟯ (ℝ × R.Carrier)), IsConeSplitting τ.conePair τ.conePair.timelike R ψ ∧
      ∀ n, ∀ s t : ℝ, s < t → τ.causality.lt ⊤ (ψ.symm (s, n)) (ψ.symm (t, n)) := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨R, ψ, h⟩ := τ.conePair.exists_smooth_splitting_timelike (K := K) τ.conePair_nonempty hP hK
  exact ⟨R, ψ, h, fun n s t hst ↦ τ.coneCausality_lt_iff.1 (h.lt Subset.rfl n hst)⟩

end Lorentz
