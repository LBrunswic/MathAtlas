import Causal.Cone.Limit
import Causal.Cone.Local
import Causal.Cone.Viability
import Causal.DominatingSlab.Growth
import Causal.DominatingSlab.Strip

/-!
# Domination on a slab

Target `T-loc-dominating-slab` (`programme/roadmap.toml`, DEC-386); layer 3. **No label is marked**: no label of `ETT.tex`. Lecture notes:
`lectures/ett/16-dominating.tex`, `def:speed-cones`, `thm:slab`.

> Assume that $\int_0^{+\infty}\frac{dr}{\omega(r)}=+\infty$. (1) There are a homeomorphism $\tau$ of $I$ onto an open interval $I'$, strictly increasing, and a
> distance $d'$ on $N$, which defines its topology and for which it is complete and geodesic, such that the causality of $C_{\lambda,\omega}$ is slower than the
> one of the static spacetime over $(N,d')$, restricted to $I'\times N$ and transported by $(t,x)\mapsto(\tau(t),x)$. (2) Let $C\subset C_{\lambda,\omega}$ be a
> closed cone field, and assume that there is a continuous vector field $X$ on $M$ with $X(y)\in C(y)$ for every $y\in M$. Then each slice $\{a\}\times N$,
> $a\in I$, is a Cauchy surface for the causality of $C$. (3) […] If $v\in\mathrm{Sol}(M)$ is equal to $u$ on a neighbourhood of $\{a\}\times N$, then $v=u$ on $M$.

The two cases, `N` a normed space and `N` a complete Riemannian manifold, have one proof, given here for

* `SpeedNorm E N`: a continuous norm of the tangent vectors of `N` which controls the distance. Instances: `SpeedNorm.ofNormed`
  (`Causal.DominatingSlab.Normed`), `SpeedNorm.ofRiemannian` (`Causal.DominatingSlab.Riemannian`).
* `Slab E F M N I`: a manifold `M` with a time and a position which make it `I × N`. Instances: `normedSlab`, `normedSlabUniv`, `manifoldSlab`.

## What is proved

* `Slab.speedCone` [`def:speed-cones`]: `C_{λ,ω}`, a `ClosedConeField`; `speedCone_nonempty`: it contains `∂ₜ`.
* `Slab.clock`: `τ(t) = ∫ₐᵗ λ`; `Slab.staticCausality`: the static causality of `thm:slab` (1).
* **`Slab.leNested_staticCausality`**, `exists_static_leNested` [`thm:slab` (1)].
* **`Slab.isCauchySurface_slice`** [`thm:slab` (2)].
* **`Slab.eq_of_determined`** [`thm:slab` (3), without the energy criterion].
* `Slab.subset_futureDomain`, `eventuallyEq_of_determined`: the domain `D⁺` of a ball of the slice contains the `(t, x)` with `t ≥ a` and
  `τ(t) + ∫₀^ρ(x) 1/ω ≤ ∫₀ᴿ 1/ω`. `ex:growing` is a case (`Growing.eventuallyEq`).

A `ConePair` is an open cone field in a closed one; `≤`, the curves and the Cauchy surfaces depend on the closed one only. The theorems are for every pair whose closed
field `C` is in `C_{λ,ω}`.

## Hypothesis checklist

| the text | here |
|---|---|
| (2): a continuous vector field in `C` | ⚠ weakened: no fibre of `C` is empty (`ClosedConeField.exists_ne_coneLe`) |
| (1): the cones `C_{λ,ω}` | ✓, and every closed cone field contained in them |
| `I` an open interval | ✓ `IsOpen I`, `I.OrdConnected` |
| `λ : I → ]0, ∞[` continuous | ✓ a map on `ℝ`, of which only the values on `I` are read |
| `N` a complete Riemannian manifold | ⚠ weakened here: proper, geodesic, with a `SpeedNorm`; the case of the text is in `Causal.DominatingSlab.Riemannian` |
| class `C^∞` | ⚠ weakened: `C¹` |
| (3): a symmetric system whose energy current is in the cones | the hypothesis is that `u` is determined by the past and by the future for the causality of `C`, which is what `thm:energy` gives (targets of `thm:bridge` and `thm:energy`) |

## SCOPE (disclosed)

* (3) for a symmetric system is not here: it is `eq_of_determined` with the theorem on the energy current.
* `x₀` and `ρ`: `ρ(x) = dist x x₀`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace MeasureTheory
open scoped Manifold NNReal

noncomputable section

namespace Causal

universe u v w

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Type v} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) 1 M]
  {N : Type w} [MetricSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]

/-! ### The norm of a velocity, and the distance -/

variable (E N) in
/-- **A norm of the velocities which gives the distance**: a continuous norm on the tangent spaces of `N`, such that a curve whose speed is
at most `h'` covers a distance at most `h b - h a`. For a Riemannian metric and its distance it is the norm of the metric. -/
structure SpeedNorm where
  /-- the norm of a tangent vector -/
  toFun : TangentBundle 𝓘(ℝ, E) N → ℝ
  continuous : Continuous toFun
  nonneg : ∀ z, 0 ≤ toFun z
  smul : ∀ (x : N) (v : TangentSpace 𝓘(ℝ, E) x) (k : ℝ), 0 < k → toFun ⟨x, k • v⟩ = k * toFun ⟨x, v⟩
  add_le : ∀ (x : N) (v v' : TangentSpace 𝓘(ℝ, E) x), toFun ⟨x, v + v'⟩ ≤ toFun ⟨x, v⟩ + toFun ⟨x, v'⟩
  eq_zero : ∀ (x : N) (v : TangentSpace 𝓘(ℝ, E) x), toFun ⟨x, v⟩ = 0 → v = 0
  dist_le : ∀ (y : ℝ → N) (h : ℝ → ℝ) (a b : ℝ), a ≤ b → (∀ t ∈ Icc a b, LipAt E y (Icc a b) t) →
    (∃ K, LipschitzOnWith K h (Icc a b)) → (∀ᵐ t : ℝ, t ∈ Ioo a b → MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) y t ∧
      DifferentiableAt ℝ h t ∧ toFun (vel E y t) ≤ deriv h t) → dist (y a) (y b) ≤ h b - h a

instance : CoeFun (SpeedNorm E N) fun _ => TangentBundle 𝓘(ℝ, E) N → ℝ := ⟨SpeedNorm.toFun⟩

theorem SpeedNorm.zero (g : SpeedNorm E N) (x : N) : g ⟨x, 0⟩ = 0 := by
  have := g.smul x 0 2 two_pos
  rw [smul_zero] at this
  linarith

/-! ### Slabs -/

variable (E F M N) in
/-- **A slab `I × N`**: a manifold `M` with a time and a position, of class `C¹`, whose differentials together are isomorphisms, and which
give a homeomorphism of `M` onto `I × N`. -/
structure Slab (I : Set ℝ) where
  /-- the time -/
  time : M → ℝ
  /-- the position -/
  pos : M → N
  contMDiff_time : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) 1 time
  contMDiff_pos : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) 1 pos
  bijective : ∀ p, Function.Bijective fun z : TangentSpace 𝓘(ℝ, F) p =>
    ((mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) time p z : ℝ), (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) pos p z : TangentSpace 𝓘(ℝ, E) (pos p)))
  isOpenEmbedding : IsOpenEmbedding fun p => (time p, pos p)
  range_eq : range (fun p => (time p, pos p)) = I ×ˢ univ

namespace Slab

variable {I : Set ℝ} (S : Slab E F M N I)

/-- `dt(z)`, the time component of a tangent vector. -/
def dt (z : TangentBundle 𝓘(ℝ, F) M) : ℝ := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) S.time z.1 z.2

/-- `dx(z)`, the space component of a tangent vector. -/
def dx (z : TangentBundle 𝓘(ℝ, F) M) : TangentBundle 𝓘(ℝ, E) N := tangentMap 𝓘(ℝ, F) 𝓘(ℝ, E) S.pos z

omit [IsManifold 𝓘(ℝ, E) 1 N] in
theorem continuous_dt : Continuous S.dt :=
  (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous).comp
    (S.contMDiff_time.continuous_tangentMap le_rfl)

theorem continuous_dx : Continuous S.dx := S.contMDiff_pos.continuous_tangentMap le_rfl

omit [IsManifold 𝓘(ℝ, F) 1 M] [IsManifold 𝓘(ℝ, E) 1 N] in
theorem dt_eq_zero {z : TangentBundle 𝓘(ℝ, F) M} (h : z.2 = 0) : S.dt z = 0 := by
  obtain ⟨p, z⟩ := z
  have h : z = 0 := h
  subst h
  exact map_zero (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) S.time p)

omit [IsManifold 𝓘(ℝ, F) 1 M] [IsManifold 𝓘(ℝ, E) 1 N] in
theorem dx_eq_zero {z : TangentBundle 𝓘(ℝ, F) M} (h : z.2 = 0) : S.dx z = ⟨S.pos z.1, 0⟩ := by
  obtain ⟨p, z⟩ := z
  have h : z = 0 := h
  subst h
  exact TotalSpace.ext rfl (heq_of_eq (map_zero (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) S.pos p)))

omit [IsManifold 𝓘(ℝ, F) 1 M] [IsManifold 𝓘(ℝ, E) 1 N] in
theorem time_mem (p : M) : S.time p ∈ I :=
  (S.range_eq ▸ mem_range_self p : (S.time p, S.pos p) ∈ I ×ˢ univ).1

omit [IsManifold 𝓘(ℝ, F) 1 M] [IsManifold 𝓘(ℝ, E) 1 N] in
theorem exists_eq {t : ℝ} (ht : t ∈ I) (x : N) : ∃ p, S.time p = t ∧ S.pos p = x := by
  obtain ⟨p, hp⟩ : (t, x) ∈ range fun p => (S.time p, S.pos p) := S.range_eq ▸ ⟨ht, trivial⟩
  exact ⟨p, congrArg Prod.fst hp, congrArg Prod.snd hp⟩

omit [IsManifold 𝓘(ℝ, F) 1 M] [IsManifold 𝓘(ℝ, E) 1 N] in
theorem eq_zero (p : M) (z : TangentSpace 𝓘(ℝ, F) p) (h1 : S.dt ⟨p, z⟩ = 0) (h2 : (S.dx ⟨p, z⟩).2 = 0) : z = 0 := by
  refine (S.bijective p).1 (Prod.ext ?_ ?_)
  · exact h1.trans (map_zero (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) S.time p)).symm
  · exact h2.trans (map_zero (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) S.pos p)).symm

/-- **The cones of bounded speed** (`def:speed-cones`): `dt(z) > 0` and `|dx(z)| ≤ λ(t) ω(ρ(x)) dt(z)`, `ρ` the distance to `x₀`. -/
def speedCone (g : SpeedNorm E N) {lam ω : ℝ → ℝ} (hlam : ContinuousOn lam I) (hω : SlowGrowth ω) (x₀ : N) : ClosedConeField F M where
  carrier := {z | 0 < S.dt z ∧ g (S.dx z) ≤ lam (S.time z.1) * ω (dist (S.pos z.1) x₀) * S.dt z}
  isCone p := by
    refine ⟨fun k v hk hv => ?_, fun v v' hv hv' => ?_⟩
    · have h1 : S.dt ⟨p, k • v⟩ = k * S.dt ⟨p, v⟩ := map_smul (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) S.time p) k v
      have h2 : S.dx ⟨p, k • v⟩ = ⟨S.pos p, k • mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) S.pos p v⟩ :=
        TotalSpace.ext rfl (heq_of_eq (map_smul (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) S.pos p) k v))
      refine ⟨by rw [h1]; exact mul_pos hk hv.1, ?_⟩
      rw [h2, g.smul _ _ _ hk, h1]
      calc k * g ⟨S.pos p, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) S.pos p v⟩ ≤ k * (lam (S.time p) * ω (dist (S.pos p) x₀) * S.dt ⟨p, v⟩) :=
            mul_le_mul_of_nonneg_left hv.2 hk.le
        _ = _ := by ring
    · have h1 : S.dt ⟨p, v + v'⟩ = S.dt ⟨p, v⟩ + S.dt ⟨p, v'⟩ := map_add (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) S.time p) v v'
      have h2 : S.dx ⟨p, v + v'⟩ = ⟨S.pos p, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) S.pos p v + mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) S.pos p v'⟩ :=
        TotalSpace.ext rfl (heq_of_eq (map_add (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) S.pos p) v v'))
      refine ⟨by rw [h1]; exact add_pos hv.1 hv'.1, ?_⟩
      rw [h2, h1]
      refine (g.add_le _ _ _).trans ((add_le_add hv.2 hv'.2).trans_eq ?_)
      ring
  full_or_regular p := Or.inr ⟨mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) S.time p, fun _ hv => hv.1⟩
  isClosed := by
    have : {z | 0 < S.dt z ∧ g (S.dx z) ≤ lam (S.time z.1) * ω (dist (S.pos z.1) x₀) * S.dt z} ∪ zeroVec F M =
        {z | g (S.dx z) ≤ lam (S.time z.1) * ω (dist (S.pos z.1) x₀) * S.dt z ∧ 0 ≤ S.dt z} := by
      ext ⟨p, z⟩
      constructor
      · rintro (⟨h1, h2⟩ | h)
        · exact ⟨h2, h1.le⟩
        · have h : z = 0 := h
          rw [mem_setOf_eq, S.dt_eq_zero h, S.dx_eq_zero h, g.zero, mul_zero]
          exact ⟨le_rfl, le_rfl⟩
      · rintro ⟨h1, h2⟩
        rcases h2.eq_or_lt with h | h
        · rw [← h, mul_zero] at h1
          exact Or.inr (S.eq_zero p z h.symm (g.eq_zero _ _ (le_antisymm h1 (g.nonneg _))))
        · exact Or.inl ⟨h, h1⟩
    rw [this]
    have hproj : Continuous fun z : TangentBundle 𝓘(ℝ, F) M => z.1 := FiberBundle.continuous_proj F _
    have h1 : Continuous fun z : TangentBundle 𝓘(ℝ, F) M => lam (S.time z.1) :=
      hlam.comp_continuous (S.contMDiff_time.continuous.comp hproj) fun z => S.time_mem z.1
    have h2 : Continuous fun z : TangentBundle 𝓘(ℝ, F) M => ω (dist (S.pos z.1) x₀) :=
      hω.continuousOn.comp_continuous ((S.contMDiff_pos.continuous.comp hproj).dist continuous_const) fun _ => dist_nonneg
    exact (isClosed_le (g.continuous.comp S.continuous_dx) ((h1.mul h2).mul S.continuous_dt)).inter
      (isClosed_le continuous_const S.continuous_dt)

/-- The vectors of the cones of bounded speed. -/
theorem mem_speedCone_iff (g : SpeedNorm E N) {lam ω : ℝ → ℝ} (hlam : ContinuousOn lam I) (hω : SlowGrowth ω) (x₀ : N)
    (z : TangentBundle 𝓘(ℝ, F) M) : z ∈ (S.speedCone g hlam hω x₀).carrier ↔
      0 < S.dt z ∧ g (S.dx z) ≤ lam (S.time z.1) * ω (dist (S.pos z.1) x₀) * S.dt z := Iff.rfl

/-! ### The clock `τ(t) = ∫ₐᵗ λ` -/

/-- **The new clock** `τ(t) = ∫ₐᵗ λ`. -/
def clock (lam : ℝ → ℝ) (a t : ℝ) : ℝ := ∫ s in a..t, lam s

section Clock

variable {lam : ℝ → ℝ} {a : ℝ}

theorem hasStrictDerivAt_clock (hIo : IsOpen I) (hI : I.OrdConnected) (hlam : ContinuousOn lam I) (ha : a ∈ I) {t : ℝ} (ht : t ∈ I) :
    HasStrictDerivAt (clock lam a) (lam t) t := by
  refine intervalIntegral.integral_hasStrictDerivAt_right ?_ ?_ (hlam.continuousAt (hIo.mem_nhds ht))
  · exact (hlam.mono (hI.uIcc_subset ha ht)).intervalIntegrable
  · exact hlam.stronglyMeasurableAtFilter hIo t ht

theorem continuousOn_clock (hIo : IsOpen I) (hI : I.OrdConnected) (hlam : ContinuousOn lam I) (ha : a ∈ I) :
    ContinuousOn (clock lam a) I := fun _ ht =>
  (hasStrictDerivAt_clock hIo hI hlam ha ht).hasDerivAt.continuousAt.continuousWithinAt

/-- **The new clock is strictly increasing**. -/
theorem strictMonoOn_clock (hIo : IsOpen I) (hI : I.OrdConnected) (hlam : ContinuousOn lam I) (hpos : ∀ t ∈ I, 0 < lam t) (ha : a ∈ I) :
    StrictMonoOn (clock lam a) I := by
  refine strictMonoOn_of_deriv_pos hI.convex (continuousOn_clock hIo hI hlam ha) fun t ht => ?_
  rw [hIo.interior_eq] at ht
  rw [(hasStrictDerivAt_clock hIo hI hlam ha ht).hasDerivAt.deriv]
  exact hpos t ht

/-- The interval of the new times. -/
theorem ordConnected_image_clock (hIo : IsOpen I) (hI : I.OrdConnected) (hlam : ContinuousOn lam I) (ha : a ∈ I) :
    (clock lam a '' I).OrdConnected :=
  (hI.isPreconnected.image _ (continuousOn_clock hIo hI hlam ha)).ordConnected

theorem isOpen_image_clock (hIo : IsOpen I) (hI : I.OrdConnected) (hlam : ContinuousOn lam I) (hpos : ∀ t ∈ I, 0 < lam t) (ha : a ∈ I) :
    IsOpen (clock lam a '' I) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨t, ht, rfl⟩
  rw [← (hasStrictDerivAt_clock hIo hI hlam ha ht).map_nhds_eq (hpos t ht).ne']
  exact image_mem_map (hIo.mem_nhds ht)

end Clock

section Change

variable {lam ω : ℝ → ℝ} {a : ℝ}

variable (lam a) in
/-- `(t, x) ↦ (τ(t), x)`, with values in `ℝ × (N, d')`. -/
def change (hω : SlowGrowth ω) (x₀ : N) [ProperSpace N] [GeodesicSpace N] (p : M) : ℝ × (hω.speedFn x₀).Space :=
  (clock lam a (S.time p), (hω.speedFn x₀).toSpace (S.pos p))

variable [ProperSpace N] [GeodesicSpace N] (hω : SlowGrowth ω) (x₀ : N)

omit [IsManifold 𝓘(ℝ, F) 1 M] [IsManifold 𝓘(ℝ, E) 1 N] in
theorem isOpenEmbedding_change (hIo : IsOpen I) (hI : I.OrdConnected) (hlam : ContinuousOn lam I) (hpos : ∀ t ∈ I, 0 < lam t)
    (ha : a ∈ I) : IsOpenEmbedding (S.change lam a hω x₀) := by
  have hcont : Continuous (S.change lam a hω x₀) :=
    ((continuousOn_clock hIo hI hlam ha).comp_continuous S.contMDiff_time.continuous S.time_mem).prodMk
      (SpeedFn.continuous_toSpace.comp S.contMDiff_pos.continuous)
  refine .of_continuous_injective_isOpenMap hcont (fun p q h => ?_) (IsOpenMap.of_nhds_le fun p => ?_)
  · refine S.isOpenEmbedding.injective (Prod.ext ?_ ?_)
    · exact (strictMonoOn_clock hIo hI hlam hpos ha).injOn (S.time_mem p) (S.time_mem q) (congrArg Prod.fst h)
    · exact (hω.speedFn x₀).toSpace.injective (congrArg Prod.snd h)
  · have h1 : S.change lam a hω x₀ = Prod.map (clock lam a) (hω.speedFn x₀).homeo ∘ fun p => (S.time p, S.pos p) := rfl
    have h2 : Filter.map (Prod.map (clock lam a) (hω.speedFn x₀).homeo) (𝓝 (S.time p, S.pos p)) =
        𝓝 (clock lam a (S.time p), (hω.speedFn x₀).homeo (S.pos p)) := by
      rw [nhds_prod_eq, ← Filter.prod_map_map_eq', (hasStrictDerivAt_clock hIo hI hlam ha (S.time_mem p)).map_nhds_eq
        (hpos _ (S.time_mem p)).ne', Homeomorph.map_nhds_eq, ← nhds_prod_eq]
    rw [h1, ← Filter.map_map, S.isOpenEmbedding.map_nhds_eq, h2]
    exact le_rfl

omit [IsManifold 𝓘(ℝ, F) 1 M] [IsManifold 𝓘(ℝ, E) 1 N] in
theorem range_change : range (S.change lam a hω x₀) = (clock lam a '' I) ×ˢ univ := by
  ext ⟨t, x⟩
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨⟨S.time p, S.time_mem p, congrArg Prod.fst hp⟩, trivial⟩
  · rintro ⟨⟨s, hs, hst⟩, -⟩
    obtain ⟨p, h1, h2⟩ := S.exists_eq hs ((hω.speedFn x₀).toSpace.symm x)
    refine ⟨p, Prod.ext ?_ ?_⟩
    · show clock lam a (S.time p) = t
      rw [h1]; exact hst
    · show (hω.speedFn x₀).toSpace (S.pos p) = x
      rw [h2]; rfl

/-- **The static causality of the slab** (`thm:slab` (1)): the static causality over `N` with the distance `d'` of the speed `ω(ρ)`, restricted to
`τ(I) × N`, and transported by `(t, x) ↦ (τ(t), x)`. -/
def staticCausality (hIo : IsOpen I) (hI : I.OrdConnected) (hlam : ContinuousOn lam I) (hpos : ∀ t ∈ I, 0 < lam t) (ha : a ∈ I) :
    Causality M :=
  stripCausality (S.change lam a hω x₀) (S.isOpenEmbedding_change hω x₀ hIo hI hlam hpos ha)

end Change

/-! ### Causal curves of bounded speed -/

section Curves

variable {lam ω : ℝ → ℝ} {a : ℝ} (g : SpeedNorm E N) (hω : SlowGrowth ω) (x₀ : N) {C : Set (TangentBundle 𝓘(ℝ, F) M)}
  {U : Set M} {γ : ℝ → M} {b c : ℝ}

/-- What the cones say of the velocity of a curve, almost everywhere. -/
theorem ae_speed_le (hIo : IsOpen I) (hI : I.OrdConnected) (hlam : ContinuousOn lam I) (ha : a ∈ I)
    (hC : C ⊆ (S.speedCone g hlam hω x₀).carrier) (hγ : IsLipCurve (C ∪ zeroVec F M) U γ b c) :
    ∀ᵐ t : ℝ, t ∈ Ioo b c → MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (S.pos ∘ γ) t ∧ ∃ k : ℝ, 0 ≤ k ∧
      HasDerivAt (fun t => clock lam a (S.time (γ t))) (lam (S.time (γ t)) * k) t ∧
      g (vel E (S.pos ∘ γ) t) ≤ lam (S.time (γ t)) * ω (dist (S.pos (γ t)) x₀) * k := by
  filter_upwards [hγ.vel_mem] with t ht htI
  obtain ⟨h1, h2⟩ := ht htI
  have hp := (S.contMDiff_pos.mdifferentiable one_ne_zero) (γ t)
  have hT := (S.contMDiff_time.mdifferentiable one_ne_zero) (γ t)
  have h3 : HasDerivAt (S.time ∘ γ) (S.dt (vel F γ t)) t := by
    have h4 := (mdifferentiableAt_iff_differentiableAt.1 (hT.comp t h1)).hasDerivAt
    have h5 : vel ℝ (S.time ∘ γ) t = tangentMap 𝓘(ℝ, F) 𝓘(ℝ, ℝ) S.time (vel F γ t) := vel_comp hT h1
    rw [vel_eq_of_hasDerivAt h4] at h5
    have h6 : deriv (S.time ∘ γ) t = S.dt (vel F γ t) := eq_of_heq (TotalSpace.mk.inj h5).2
    rwa [h6] at h4
  refine ⟨hp.comp t h1, S.dt (vel F γ t), ?_, ?_, ?_⟩
  · rcases h2 with h2 | h2
    · exact (hC h2).1.le
    · have h2 : (vel F γ t).2 = 0 := h2
      exact (S.dt_eq_zero h2).ge
  · exact (hasStrictDerivAt_clock hIo hI hlam ha (S.time_mem (γ t))).hasDerivAt.comp t h3
  · rw [vel_comp hp h1]
    rcases h2 with h2 | h2
    · exact (hC h2).2
    · have h2 : (vel F γ t).2 = 0 := h2
      change g (S.dx (vel F γ t)) ≤ _
      rw [S.dx_eq_zero h2, g.zero, S.dt_eq_zero h2, mul_zero]

omit [IsManifold 𝓘(ℝ, E) 1 N] in
theorem exists_lipschitzOnWith_clock (hIo : IsOpen I) (hI : I.OrdConnected) (hlam : ContinuousOn lam I) (ha : a ∈ I)
    (hγ : IsLipCurve C U γ b c) : ∃ K, LipschitzOnWith K (fun t => clock lam a (S.time (γ t))) (Icc b c) := by
  have hl : LocallyLipschitzOn (Icc b c) fun t => clock lam a (S.time (γ t)) := fun t ht => by
    obtain ⟨K, O, hO, hK⟩ := (hγ.lip t ht).comp_vec (f := S.time) S.contMDiff_time.contMDiffAt
    obtain ⟨K', V, hV, hK'⟩ :=
      (hasStrictDerivAt_clock hIo hI hlam ha (S.time_mem (γ t))).hasStrictFDerivAt.exists_lipschitzOnWith
    have hc : ContinuousWithinAt (fun t => S.time (γ t)) (Icc b c) t :=
      S.contMDiff_time.continuous.continuousAt.comp_continuousWithinAt (hγ.lip t ht).1
    exact ⟨K' * K, O ∩ (fun t => S.time (γ t)) ⁻¹' V, inter_mem hO (hc hV), hK'.comp (hK.mono inter_subset_left)
      fun s hs => hs.2⟩
  exact hl.exists_lipschitzOnWith_of_compact isCompact_Icc

theorem monotoneOn_clock (hIo : IsOpen I) (hI : I.OrdConnected) (hlam : ContinuousOn lam I) (hpos : ∀ t ∈ I, 0 < lam t) (ha : a ∈ I)
    (hC : C ⊆ (S.speedCone g hlam hω x₀).carrier) (hγ : IsLipCurve (C ∪ zeroVec F M) U γ b c) :
    MonotoneOn (fun t => clock lam a (S.time (γ t))) (Icc b c) := by
  obtain ⟨K, hK⟩ := S.exists_lipschitzOnWith_clock hIo hI hlam ha hγ
  refine monotoneOn_of_ae_deriv_nonneg (fun t _ => ⟨K, _, self_mem_nhdsWithin, hK⟩) ?_
  filter_upwards [S.ae_speed_le g hω x₀ hIo hI hlam ha hC hγ] with t ht htI
  obtain ⟨-, k, hk, h1, -⟩ := ht htI
  rw [h1.deriv]
  exact mul_nonneg (hpos _ (S.time_mem _)).le hk

/-- **The distance covered, in the new time**: if `ω(ρ) ≤ K` between `s` and `s'`, it is at most `K (τ(t(s')) - τ(t(s)))`. -/
theorem dist_pos_le (hIo : IsOpen I) (hI : I.OrdConnected) (hlam : ContinuousOn lam I) (hpos : ∀ t ∈ I, 0 < lam t) (ha : a ∈ I)
    (hC : C ⊆ (S.speedCone g hlam hω x₀).carrier) (hγ : IsLipCurve (C ∪ zeroVec F M) U γ b c) {s s' : ℝ} (hs : b ≤ s) (hss : s ≤ s')
    (hs' : s' ≤ c) {K : ℝ} (hK : ∀ r ∈ Icc s s', ω (dist (S.pos (γ r)) x₀) ≤ K) :
    dist (S.pos (γ s)) (S.pos (γ s')) ≤ K * (clock lam a (S.time (γ s')) - clock lam a (S.time (γ s))) := by
  obtain ⟨L, hL⟩ := S.exists_lipschitzOnWith_clock hIo hI hlam ha hγ
  have hsub : Icc s s' ⊆ Icc b c := Icc_subset_Icc hs hs'
  have h := g.dist_le (S.pos ∘ γ) (fun t => K * clock lam a (S.time (γ t))) s s' hss
    (fun t ht => ((hγ.lip t (hsub ht)).mono hsub).comp S.contMDiff_pos.contMDiffAt)
    ⟨‖K‖₊ * L, ((LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, ← mul_sub, abs_mul, coe_nnnorm, Real.norm_eq_abs, Real.dist_eq]) : LipschitzWith ‖K‖₊ fun x : ℝ => K * x).comp_lipschitzOnWith
      (hL.mono hsub)⟩ ?_
  · refine h.trans_eq ?_
    ring
  · filter_upwards [S.ae_speed_le g hω x₀ hIo hI hlam ha hC hγ] with t ht htI
    obtain ⟨h1, k, hk, h2, h3⟩ := ht (Ioo_subset_Ioo hs hs' htI)
    refine ⟨h1, (h2.const_mul K).differentiableAt, ?_⟩
    rw [(h2.const_mul K).deriv]
    refine h3.trans ?_
    have h4 := hK t (Ioo_subset_Icc_self htI)
    have h5 := mul_nonneg (hpos _ (S.time_mem (γ t))).le hk
    nlinarith

/-- **In the new time, the position of a causal curve is a run at the speed `ω(ρ)`.** -/
theorem exists_isRun (hIo : IsOpen I) (hI : I.OrdConnected) (hlam : ContinuousOn lam I) (hpos : ∀ t ∈ I, 0 < lam t) (ha : a ∈ I)
    (hC : C ⊆ (S.speedCone g hlam hω x₀).carrier) (hγ : IsLipCurve (C ∪ zeroVec F M) U γ b c) :
    ∃ y : ℝ → N, IsRun (hω.speedFn x₀).w y (clock lam a (S.time (γ b))) (clock lam a (S.time (γ c))) ∧
      (∀ r ∈ Icc b c, y (clock lam a (S.time (γ r))) = S.pos (γ r)) ∧
      ∀ u ∈ Icc (clock lam a (S.time (γ b))) (clock lam a (S.time (γ c))), ∃ r ∈ Icc b c, clock lam a (S.time (γ r)) = u := by
  set σ : ℝ → ℝ := fun t => clock lam a (S.time (γ t)) with hσ
  obtain ⟨L, hL⟩ := S.exists_lipschitzOnWith_clock (a := a) hIo hI hlam ha hγ
  have hmono : MonotoneOn σ (Icc b c) := S.monotoneOn_clock g hω x₀ hIo hI hlam hpos ha hC hγ
  have hsurj : ∀ u ∈ Icc (σ b) (σ c), ∃ r ∈ Icc b c, σ r = u := fun u hu => intermediate_value_Icc hγ.le hL.continuousOn hu
  -- a bound of the speed along the whole curve
  have hcx : ContinuousOn (fun r => ω (dist (S.pos (γ r)) x₀)) (Icc b c) := by
    have h1 : Continuous fun p => ω (dist (S.pos p) x₀) :=
      hω.continuousOn.comp_continuous (S.contMDiff_pos.continuous.dist continuous_const) fun _ => dist_nonneg
    exact h1.comp_continuousOn hγ.continuousOn
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image hcx
  have hdist : ∀ r ∈ Icc b c, ∀ r' ∈ Icc b c, dist (S.pos (γ r)) (S.pos (γ r')) ≤ K * |σ r - σ r'| := by
    have key : ∀ r ∈ Icc b c, ∀ r' ∈ Icc b c, r ≤ r' → dist (S.pos (γ r)) (S.pos (γ r')) ≤ K * |σ r - σ r'| := fun r hr r' hr' h => by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hmono hr hr' h))]
      exact S.dist_pos_le g hω x₀ hIo hI hlam hpos ha hC hγ hr.1 h hr'.2 fun q hq =>
        hK ⟨q, ⟨hr.1.trans hq.1, hq.2.trans hr'.2⟩, rfl⟩
    intro r hr r' hr'
    rcases le_total r r' with h | h
    · exact key r hr r' hr' h
    · rw [dist_comm, abs_sub_comm]; exact key r' hr' r hr h
  have hK0 : 0 ≤ K := (hω.pos _ dist_nonneg).le.trans (hK ⟨b, ⟨le_rfl, hγ.le⟩, rfl⟩)
  classical
  choose! ρ hρ hσρ using hsurj
  have hy : ∀ r ∈ Icc b c, S.pos (γ (ρ (σ r))) = S.pos (γ r) := fun r hr => by
    have hu : σ r ∈ Icc (σ b) (σ c) := ⟨hmono ⟨le_rfl, hγ.le⟩ hr hr.1, hmono hr ⟨hγ.le, le_rfl⟩ hr.2⟩
    have := hdist _ (hρ _ hu) r hr
    rw [hσρ _ hu, sub_self, abs_zero, mul_zero] at this
    exact dist_le_zero.1 this
  refine ⟨fun u => S.pos (γ (ρ u)), ⟨?_, fun u u' h1 h2 h3 K' hK' => ?_⟩, hy, fun u hu => ⟨ρ u, hρ u hu, hσρ u hu⟩⟩
  · refine LipschitzOnWith.continuousOn (K := K.toNNReal) (LipschitzOnWith.of_dist_le_mul fun u hu u' hu' => ?_)
    have := hdist _ (hρ u hu) _ (hρ u' hu')
    rwa [hσρ u hu, hσρ u' hu', ← Real.dist_eq, ← Real.coe_toNNReal K hK0] at this
  · have hu : u ∈ Icc (σ b) (σ c) := ⟨h1, h2.trans h3⟩
    have hu' : u' ∈ Icc (σ b) (σ c) := ⟨h1.trans h2, h3⟩
    rcases h2.eq_or_lt with rfl | hlt
    · rw [dist_self, sub_self, mul_zero]
    have hr : ρ u ≤ ρ u' := by
      by_contra h
      have := hmono (hρ u' hu') (hρ u hu) (not_le.1 h).le
      rw [hσρ u hu, hσρ u' hu'] at this
      linarith
    have := S.dist_pos_le g hω x₀ hIo hI hlam hpos ha hC hγ (hρ u hu).1 hr (hρ u' hu').2 (K := K') fun q hq => by
      have hq' : q ∈ Icc b c := ⟨(hρ u hu).1.trans hq.1, hq.2.trans (hρ u' hu').2⟩
      rw [← hy q hq']
      refine hK' (σ q) ⟨?_, ?_⟩
      · rw [← hσρ u hu]; exact hmono (hρ u hu) hq' hq.1
      · rw [← hσρ u' hu']; exact hmono hq' (hρ u' hu') hq.2
    have e1 : clock lam a (S.time (γ (ρ u))) = u := hσρ u hu
    have e2 : clock lam a (S.time (γ (ρ u'))) = u' := hσρ u' hu'
    rwa [e1, e2] at this

end Curves

/-! ### The theorem -/

section Theorem

variable [ProperSpace N] [GeodesicSpace N] {lam ω : ℝ → ℝ} {a : ℝ} (g : SpeedNorm E N) (hω : SlowGrowth ω) (x₀ : N) (P : ConePair F M)

/-- **`thm:slab` (1)**: a cone field whose speed is at most `λ(t) ω(ρ(x))` is slower than the static causality of the slab. -/
theorem leNested_staticCausality (hIo : IsOpen I) (hI : I.OrdConnected) (hlam : ContinuousOn lam I) (hpos : ∀ t ∈ I, 0 < lam t)
    (ha : a ∈ I) (hP : P.causal.carrier ⊆ (S.speedCone g hlam hω x₀).carrier) :
    P.causality.LeNested (S.staticCausality hω x₀ hIo hI hlam hpos ha) := by
  refine stripCausality.leNested_iff.2 ?_
  rintro U _ _ ⟨γ, b, c, hγ, rfl, rfl⟩
  obtain ⟨y, h1, h2, h3⟩ := S.exists_isRun g hω x₀ hIo hI hlam hpos ha hP hγ
  refine ⟨S.monotoneOn_clock g hω x₀ hIo hI hlam hpos ha hP hγ ⟨le_rfl, hγ.le⟩ ⟨hγ.le, le_rfl⟩ hγ.le,
    fun u => (hω.speedFn x₀).toSpace (y u), congrArg _ (h2 b ⟨le_rfl, hγ.le⟩), congrArg _ (h2 c ⟨hγ.le, le_rfl⟩), h1.lipOn, fun u hu => ?_⟩
  obtain ⟨r, hr, rfl⟩ := h3 u hu
  exact ⟨γ r, hγ.mem r hr, Prod.ext rfl (congrArg (hω.speedFn x₀).toSpace (h2 r hr).symm)⟩

/-- **`thm:slab` (1), as in the text**: there are a clock `τ`, strictly increasing and continuous on `I`, whose image is an open interval, and a
distance on `N` which defines its topology and for which it is complete, geodesic and separable, such that every cone field whose speed is at most
`λ(t) ω(ρ(x))` is slower than the static causality over this space, restricted to `τ(I) × N`, and transported by `(t, x) ↦ (τ(t), x)`. -/
theorem exists_static_leNested (hIo : IsOpen I) (hI : I.OrdConnected) (hIne : I.Nonempty) (hlam : ContinuousOn lam I)
    (hpos : ∀ t ∈ I, 0 < lam t) : ∃ (τ : ℝ → ℝ) (X : Type w) (_ : MetricSpace X) (_ : GeodesicSpace X) (_ : CompleteSpace X) (_ : SeparableSpace X) (e : N ≃ₜ X)
      (hf : IsOpenEmbedding fun p : M => (τ (S.time p), e (S.pos p))), StrictMonoOn τ I ∧ ContinuousOn τ I ∧ IsOpen (τ '' I) ∧
        (τ '' I).OrdConnected ∧ range (fun p : M => (τ (S.time p), e (S.pos p))) = (τ '' I) ×ˢ univ ∧
        ∀ P : ConePair F M, P.causal.carrier ⊆ (S.speedCone g hlam hω x₀).carrier →
          P.causality.LeNested (stripCausality (fun p : M => (τ (S.time p), e (S.pos p))) hf) := by
  obtain ⟨a, ha⟩ := hIne
  exact ⟨clock lam a, (hω.speedFn x₀).Space, inferInstance, inferInstance, inferInstance, inferInstance, (hω.speedFn x₀).homeo,
    S.isOpenEmbedding_change hω x₀ hIo hI hlam hpos ha, strictMonoOn_clock hIo hI hlam hpos ha, continuousOn_clock hIo hI hlam ha,
    isOpen_image_clock hIo hI hlam hpos ha, ordConnected_image_clock hIo hI hlam ha, S.range_change hω x₀,
    fun P hP => S.leNested_staticCausality g hω x₀ P hIo hI hlam hpos ha hP⟩

include S in
omit [IsManifold 𝓘(ℝ, F) 1 M] [IsManifold 𝓘(ℝ, E) 1 N] [GeodesicSpace N] in
/-- The topology of a slab over a proper space. -/
theorem topology [FiniteDimensional ℝ F] : T2Space M ∧ SecondCountableTopology M ∧ SigmaCompactSpace M := by
  haveI : T2Space M := S.isOpenEmbedding.isEmbedding.t2Space
  haveI : SecondCountableTopology M := S.isOpenEmbedding.isEmbedding.secondCountableTopology
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace F M
  exact ⟨inferInstance, inferInstance, inferInstance⟩

omit [ProperSpace N] [GeodesicSpace N] in
theorem isRegularCone_of_subset (hlam : ContinuousOn lam I)
    (hP : P.causal.carrier ⊆ (S.speedCone g hlam hω x₀).carrier) (p : M) : IsRegularCone (coneAt P.causal.carrier p) :=
  ⟨mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) S.time p, fun _ hv => (hP hv).1⟩

theorem _root_.Causal.ConePair.smallClosedLe [FiniteDimensional ℝ F] (hreg : ∀ p, IsRegularCone (coneAt P.causal.carrier p)) :
    P.causality.SmallClosedLe := fun p O hp => by
  obtain ⟨U, V, h1, h2, h3, h4, -⟩ := P.exists_opens_closure_le (hreg p) (O.isOpen.mem_nhds hp)
  exact ⟨U, h2.trans h3, h1, h4⟩

/-- A cone field without empty nor full fibre has no point which is an end. -/
theorem _root_.Causal.ConePair.noCausalEndpoint_of_nonempty [FiniteDimensional ℝ F] [T2Space M] [SigmaCompactSpace M]
    (hreg : ∀ p, IsRegularCone (coneAt P.causal.carrier p)) (hne : ∀ p, (coneAt P.causal.carrier p).Nonempty) :
    P.causality.NoCausalEndpoint := by
  refine ⟨Causality.noPastEndpoint_def.2 fun p h => ?_, fun p h => ?_⟩
  · obtain ⟨y, hy, hyp⟩ := P.causal.exists_ne_coneLe_left hreg hne p
    have h1 : y ∈ P.causality.Jminus ⊤ {p} := by
      rw [Precausality.mem_Jminus_singleton]; exact hy
    rw [h] at h1
    exact hyp h1
  · obtain ⟨y, hy, hyp⟩ := P.causal.exists_ne_coneLe hreg hne p
    have h1 : y ∈ P.causality.Jplus ⊤ {p} := by
      rw [Precausality.mem_Jplus_singleton]; exact hy
    rw [h] at h1
    exact hyp h1

variable [FiniteDimensional ℝ F]

/-- **`thm:slab` (2)**: if no fibre of the cone field is empty, each slice is a Cauchy surface for its causality. -/
theorem isCauchySurface_slice (hIo : IsOpen I) (hI : I.OrdConnected) (hlam : ContinuousOn lam I) (hpos : ∀ t ∈ I, 0 < lam t)
    (hP : P.causal.carrier ⊆ (S.speedCone g hlam hω x₀).carrier) (hne : ∀ p, (coneAt P.causal.carrier p).Nonempty) (ha : a ∈ I) :
    P.causality.IsCauchySurface {p | S.time p = a} := by
  obtain ⟨_, _, _⟩ := S.topology
  have hreg := S.isRegularCone_of_subset g hω x₀ P hlam hP
  have h := stripCausality.isCauchySurface_slice_of_leNested (S.range_change (lam := lam) (a := a) hω x₀)
    (ordConnected_image_clock hIo hI hlam ha) (S.leNested_staticCausality g hω x₀ P hIo hI hlam hpos ha hP)
    P.causality_causallyArcConnected (P.noCausalEndpoint_of_nonempty hreg hne) (P.smallClosedLe hreg) ⟨a, ha, rfl⟩
  have he : {p | (S.change lam a hω x₀ p).1 = clock lam a a} = {p | S.time p = a} := by
    ext p
    exact ⟨fun h => (strictMonoOn_clock hIo hI hlam hpos ha).injOn (S.time_mem p) ha h, fun h => congrArg (clock lam a) h⟩
  rwa [he] at h

omit [IsManifold 𝓘(ℝ, F) 1 M] [IsManifold 𝓘(ℝ, E) 1 N] [ProperSpace N] [GeodesicSpace N] [FiniteDimensional ℝ F] in
theorem isClosed_slice : IsClosed {p | S.time p = a} := isClosed_singleton.preimage S.contMDiff_time.continuous

/-- **`thm:slab` (3), what does not depend on the energy criterion**: let `u` be determined by the past and by the future for the causality of
`P`, and `v` a solution which is equal to `u` near the slice `{t = a}`. Then `v = u`. -/
theorem eq_of_determined {B : Type*} {Eq : Equation M B} (hIo : IsOpen I) (hI : I.OrdConnected) (hlam : ContinuousOn lam I)
    (hpos : ∀ t ∈ I, 0 < lam t) (hP : P.causal.carrier ⊆ (S.speedCone g hlam hω x₀).carrier)
    (hne : ∀ p, (coneAt P.causal.carrier p).Nonempty) (ha : a ∈ I) {u v : M → B} (hp : P.causality.DeterminedByPast Eq u)
    (hf : P.causality.DeterminedByFuture Eq u) (hv : Eq.IsSolution v) {O : Set M} (hO : O ∈ 𝓝ˢ {p | S.time p = a}) (huv : EqOn v u O) :
    v = u := by
  obtain ⟨_, _, _⟩ := S.topology
  exact Causality.IsCauchySurface.eq_of_determined P.causality_causallyArcConnected hp hf
    (S.isCauchySurface_slice g hω x₀ P hIo hI hlam hpos hP hne ha) S.isClosed_slice hv
    fun x hx => mem_of_superset (mem_nhdsSet_iff_forall.1 hO x hx) huv

omit [ProperSpace N] [GeodesicSpace N] [FiniteDimensional ℝ F] in
/-- The cones of bounded speed have no empty fibre: they contain `∂ₜ`. -/
theorem speedCone_nonempty (hlam : ContinuousOn lam I) (hpos : ∀ t ∈ I, 0 < lam t) (p : M) :
    (coneAt (S.speedCone g hlam hω x₀).carrier p).Nonempty := by
  obtain ⟨z, hz⟩ := (S.bijective p).2 ((1 : ℝ), 0)
  have h1 : S.dt ⟨p, z⟩ = 1 := congrArg Prod.fst hz
  have h2 : S.dx ⟨p, z⟩ = ⟨S.pos p, 0⟩ := TotalSpace.ext rfl (heq_of_eq (congrArg Prod.snd hz))
  refine ⟨z, by rw [h1]; exact one_pos, ?_⟩
  rw [h1, h2, g.zero, mul_one]
  exact mul_nonneg (hpos _ (S.time_mem _)).le (hω.pos _ dist_nonneg).le

/-- **A domain of dependence, known in advance**: if `τ(t) - τ(a) + G(ρ(x)) ≤ G(R)`, with `t ≥ a` and `G(r) = ∫₀ʳ 1/ω`, the event `(t, x)` is
in the domain `D⁺` of the closed ball of radius `R` of the slice `{t = a}`. -/
theorem subset_futureDomain (hIo : IsOpen I) (hI : I.OrdConnected) (hlam : ContinuousOn lam I) (hpos : ∀ t ∈ I, 0 < lam t)
    (hP : P.causal.carrier ⊆ (S.speedCone g hlam hω x₀).carrier) (hne : ∀ p, (coneAt P.causal.carrier p).Nonempty) (ha : a ∈ I) (R : ℝ) :
    {p | a ≤ S.time p ∧ clock lam a (S.time p) + growthTime ω (dist (S.pos p) x₀) ≤ growthTime ω R} ⊆
      P.causality.futureDomain ⊤ {p | S.time p = a ∧ dist (S.pos p) x₀ ≤ R} := by
  obtain ⟨_, _, _⟩ := S.topology
  have hreg := S.isRegularCone_of_subset g hω x₀ P hlam hP
  have hle := S.leNested_staticCausality g hω x₀ P hIo hI hlam hpos ha hP
  refine Subset.trans ?_ (Causality.futureDomain_subset_of_leNested hle P.causality_causallyArcConnected
    (Causality.LeNested.isCausal hle stripCausality.isCausal) (P.noCausalEndpoint_of_nonempty hreg hne).1
    fun p _ => (P.smallClosedLe hreg).localLimitsAt ⊤ p)
  rintro p ⟨hap, hpR⟩
  refine ⟨trivial, fun J c b hc hb hcb => ?_⟩
  have hsm := strictMonoOn_clock hIo hI hlam hpos ha
  obtain ⟨s, hs, hsb, hsa⟩ := stripCausality.exists_time_eq_of_pastInextensible (S.range_change (lam := lam) (a := a) hω x₀)
    (ordConnected_image_clock hIo hI hlam ha) ⟨a, ha, rfl⟩ hc hb.1 (by
      rw [hcb]; exact hsm.monotoneOn ha (S.time_mem p) hap)
  have h1 := stripCausality.dist_le (hc.1.le_of_le hs hb.1 hsb)
  rw [hcb, hsa] at h1
  have h0 : clock lam a a = 0 := intervalIntegral.integral_same
  have h2 := hω.growthTime_dist_le x₀ (S.pos p) (S.pos (c s))
  have h3 : dist ((hω.speedFn x₀).toSpace (S.pos p)) ((hω.speedFn x₀).toSpace (S.pos (c s))) ≤ clock lam a (S.time p) - clock lam a a := by
    rw [dist_comm]; exact h1
  refine ⟨c s, ⟨s, hs, rfl⟩, hsm.injOn (S.time_mem _) ha hsa, hω.strictMono_growthTime.le_iff_le.1 ?_⟩
  linarith

/-- **What a ball of the slice determines** (`ex:growing`, in general). -/
theorem eventuallyEq_of_determined {B : Type*} {Eq : Equation M B} (hIo : IsOpen I) (hI : I.OrdConnected) (hlam : ContinuousOn lam I)
    (hpos : ∀ t ∈ I, 0 < lam t) (hP : P.causal.carrier ⊆ (S.speedCone g hlam hω x₀).carrier)
    (hne : ∀ p, (coneAt P.causal.carrier p).Nonempty) (ha : a ∈ I) {R : ℝ} {u v : M → B} (hu : P.causality.DeterminedByPast Eq u)
    (hv : Eq.IsSolution v) {O : Set M} (hO : O ∈ 𝓝ˢ {p | S.time p = a ∧ dist (S.pos p) x₀ ≤ R}) (huv : EqOn v u O) {p : M}
    (hp : a ≤ S.time p) (hpR : clock lam a (S.time p) + growthTime ω (dist (S.pos p) x₀) ≤ growthTime ω R) : v =ᶠ[𝓝 p] u := by
  obtain ⟨_, _, _⟩ := S.topology
  refine hu.eventuallyEq_of_eqOn P.causality_causallyArcConnected ?_ hv hO huv
    (S.subset_futureDomain g hω x₀ P hIo hI hlam hpos hP hne ha R ⟨hp, hpR⟩)
  exact S.isClosed_slice.inter (isClosed_le (S.contMDiff_pos.continuous.dist continuous_const) continuous_const)

end Theorem

end Slab

end Causal
