import GXScaffold.BTZ.SurjConstruct
import GXScaffold.BTZ.DeformationSpace

/-! `Hol ∘ Reg` is onto, and a bijection, for `s ≥ 1`, `2g − 2 + s > 0`: `GX.SurjConstruct.exists_realization` is `IsRealized ρ` by unfolding. For `T-btz-surjective`. -/

namespace GX.DeformationSpace

open Function BTZAdm

variable {g s : ℕ}

theorem isRealized_of_isAdmissible (hgs : 0 < 2 * (g : ℤ) - 2 + s) (hs : 0 < s) {ρ : SurfaceGroup g s →* Causal.Flat.isom 2} (h : IsAdmissible ρ) : IsRealized ρ :=
  SurjConstruct.exists_realization hgs hs h

theorem hol_surjective (hgs : 0 < 2 * (g : ℤ) - 2 + s) (hs : 0 < s) : Surjective (hol (g := g) hgs) :=
  (hol_surjective_iff hgs).2 fun _ h => isRealized_of_isAdmissible hgs hs h

theorem hol_bijective (hgs : 0 < 2 * (g : ℤ) - 2 + s) (hs : 0 < s) : Bijective (hol (g := g) hgs) := ⟨hol_injective hgs hs, hol_surjective hgs hs⟩

/-- With the sense of the generators fixed. -/
theorem hol_bijOn_direct (hgs : 0 < 2 * (g : ℤ) - 2 + s) (hs : 0 < s) : Set.BijOn (hol (g := g) hgs) {x : DefSpace g s | x.IsDirect} {a | a.IsDirect} :=
  (bijective_iff_bijOn_direct hgs hs).1 (hol_bijective hgs hs)

#print axioms hol_bijective
#print axioms hol_bijOn_direct

end GX.DeformationSpace
