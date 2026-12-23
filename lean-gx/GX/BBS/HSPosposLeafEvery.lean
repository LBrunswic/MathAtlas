import GX.BBS.HSPosposLeafPast
import GX.BBS.HSPosposLeafCover
import GX.BBS.HSPosposIso
import GX.BBS.HSIsotropicTotal

/-!
# The pospos surgery for `λ < −tanh(ζ/4)`: every leaf of the surgered de Sitter region runs from a photon of `regPiece .bdMinus` to a photon of `regPiece .bdPlus`, except the leaf that ends at the apex `ȳ` and the leaf that starts at the apex `x̄`

Research target `T-bbs-pospos-leaf-every` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md`
N61 § 5): « every leaf » in the sentence of `bbsrem:pospos`
(`papers/bbs/legacy/labeled/colI_v1.tex` l.2169–2171), read on DEC-296's surgered surface
(`GX.PosposCausal.Surf hζ λ`, `u₀ = baseU = [1 : 0]`, `P_λ = PosposGlue.parab λ`), for every `ζ > 0`
and every `λ < −tanh(ζ/4)`. **No label is marked**: `bbsrem:pospos` claims more (the necessity of
positivity in `bbsprop:hyphyp`), and which sign of `λ` is the printed « negative way » (l.2169) is
not decided here. 0 `sorry`, standard axioms only.

> But if the surgery is performed in the negative way, with a sufficiently big parabolic
> element, the closed leaves of $\cF_{2}$ in $T$ are destroyed, and every leaf of the new
> foliation $\cF_{2}$ in the new singular surface joins the two boundary components of the de
> Sitter region, which is therefore causal. (l.2169–2171)

## Main declarations

Namespace `PosposLeafEvery`. `B = B_ζ = HS.boost 1 ζ`; `cutPt v` (`ℓpt v`) is the point of the cut
leaf with fixed label `ι₋₁ = v ≠ u₀`; `→⁺` is `IsoFutLeafRel 1`; `bdPt t` the photon of angle `2πt`.

* **Rays.** `FutRay p c a b`: `c` on `[a, b[`, in `range ι₁`, with `p →⁺ c t` and `c t →⁺ c t′` for
  `t ≤ t′`; `PastRay p c a b`: `c` on `]a, b]`, with `c t →⁺ p`. `RunsTo p q`, `ComesFrom p q`: such a
  ray converges to `q`. The continuity of `c` is not stated (SCOPE (a)). `FutPhoton p`: `RunsTo p q` for some `q ∈ regPiece .bdPlus`; `PastPhoton p`:
  `ComesFrom p q` for some `q ∈ regPiece .bdMinus`.
* **Exceptional leaves.** `FutExceptional p`: some `ℓpt w` with `P_λ w = B u₀` has `p →⁺ ℓpt w` or
  `ℓpt w →⁺ p`; `PastExceptional p`: some `ℓpt w` with `B w = u₀` has `ℓpt w →⁺ p` or `p →⁺ ℓpt w`.
* **(1) Every leaf** `region_leaf_every`: for **every** `p ∈ region hζ λ`, (`PastPhoton p` or
  `PastExceptional p`) and (`FutPhoton p` or `FutExceptional p`), written out. The rays start at `p`
  itself, on whichever side of `p` the leaf meets the cut leaf: by the fixed label `b` of `p`
  (`GX.PosposLeafCover.band_to_cutLeaf`, `band_from_cutLeaf`), either `p →⁺ ℓpt (B⁻¹ b)`, and the
  ray of `GX.PosposLeafEnds.photon_end` is transported by transitivity (`cutPt_future`); or `b` is on
  the exit arc with `F p < F b`, the cut leaf is met before `p`, and the leaf goes from `p` directly to
  the photon `ι₁ (π b)`, or `b = B u₀` (`band_future`). Dually in the past (`cutPt_past`,
  `band_past`, the photon `ι₁ (π (−b))`, or `b = u₀`).
* **(2) The alternatives exclude each other** `futPhoton_iff_not_exceptional`,
  `pastPhoton_iff_not_exceptional`: on the region, `FutPhoton p ↔ ¬ FutExceptional p` and
  `PastPhoton p ↔ ¬ PastExceptional p`. Hence `leaf_joins`: a leaf exceptional on neither side has a past
  ray from a photon of `regPiece .bdMinus` and a future ray to a photon of `regPiece .bdPlus`, the
  points of the first before those of the second. `exists_exceptional`: both kinds of exceptional
  leaves exist, without photon end on that side.
  Proof: `GX.SingularHSStructure.isoFutLeafRel_total` (`rel_total`), the time function `ψ` of
  `GX.PosposCausal` (continuous on the region, `continuousAt_psi`, strictly increasing along the leaf
  chains, `rel_spec`), so an interval of the leaf order is compact in the region
  (`mem_of_between`); two increasing rays from one point are then cofinal in each other, and cannot have
  a photon and an apex as limits (`rays_exclusive`).
* **(3) The ends at the apices** `region_leaf_every_completed`: with the cut chart `D` and the
  HS-isomorphism `Φ` of `GX.PosposIso.pospos_complete_iso`, an exceptional leaf has a future ray `c`
  from `p` with `Φ (c t) → ȳ`, resp. a past ray to `p` with `Φ (c t) → x̄`. The ray is the leaf over the
  fixed label `B u₀` with moving label increasing to it (`FutExc`), resp. over `u₀` with moving label
  decreasing to it (`PastExc`). Its points, moved by `B⁻¹` in the future case, lie on one segment of
  `x = −u₀` (`exists_dir`), so the cut-open chart read backwards sends them to one meridian of `𝔢(L)`,
  at height tending to `π`, resp. `0` (`tendsto_symm_of_dir`, `tendsto_yBar`, `tendsto_xBar`).
* **Instance** `leaf_every_one_instance` (`ζ = 1`, `λ = −1`): `p` with moving label `B_{1/2} u₀` and fixed
  label `[3 : 1]`, off the cut leaf, with `ℓpt [1 : −1] →⁺ ℓpt [1 : 1] →⁺ p`: its leaf runs from
  `ι₁ (π (−B₁ [3 : −1]))` to `ι₁ (π [3 : 1])` and is exceptional on neither side.

## Hypothesis checklist

| roadmap (T-bbs-pospos-leaf-every) / N61 § 5 | here |
|---|---|
| `ζ > 0`, `λ < −tanh(ζ/4)`, every `p ∈ region hζ λ` | ✓ carried, no other hypothesis |
| the future `1`-leaf from `p` accumulates on a photon of `regPiece .bdPlus`, or passes `ℓpt w` with `P_λ w = B u₀` | ✓ `region_leaf_every`, second conjunct (limit of an increasing ray from `p`) |
| the past `1`-leaf from `p` accumulates on a photon of `regPiece .bdMinus`, or passes `ℓpt w` with `B w = u₀` | ✓ `region_leaf_every`, first conjunct |
| both for one leaf | ✓ both rays are based at `p`; `leaf_joins` |
| `p` compared with the ray by `isoFutLeafRel_total` | not needed for (1), where the rays are built from `p`; used in (2) |
| « the exceptional leaves end at the apices » (optional second clause) | ✓ `region_leaf_every_completed` |
| `leaf_joins`: the leaf is exceptional on neither side | ✓ met by `leaf_every_one_instance` |
| instance `ζ = 1`, `λ = −1` | ✓ `leaf_every_one_instance`, not exceptional on either side |
| do not decide the sign of l.2169 | ✓ not decided |

## SCOPE (disclosed)

* **(a) Readings.** As `GX.BBS.HSPosposLeafEnds` SCOPE (a): the leaves of `𝓕₂` are the `1`-isotropic
  leaves, and « the future leaf from `x` reaches `y` » is `IsoFutLeafRel 1 x y`. « Every leaf » is read
  pointwise: every point of the region. A ray is a family of points of the leaf, increasing for
  `→⁺`; that `c` is continuous is not required by `FutRay` and `PastRay`, nor stated. Continuous
  parametrisations of the two half-leaves, with the same photon ends, are in
  `GX.PosposLeafClosure.leaf_closure` and `GX.PosposLeafClosure.ends_eq`.
* **(b) « Passes a cut-leaf point »** is a statement on the leaf of `p`, in either order: when `p` lies
  beyond the last meeting with the cut leaf, the exceptional point `ℓpt w` is before `p` in the
  future case (after `p` in the past case). The ray of (3) starts from `p` in both cases.
* **(c) The printed sentence.** On the surgered surface without `x̄`, `ȳ`, it holds for the leaves
  exceptional on neither side, and `exists_exceptional` gives leaves with no photon end on one side (one leaf
  may be exceptional on both: one is at `λ = −coth(ζ/2)`, `GX.PosposLeafClosure.exists_both_exceptional`); on the completed surface these end at the singular points `x̄`, `ȳ`. « The two boundary components » are
  identified as two circles, one through `x̄` and one through `ȳ`, in
  `GX.PosposSingleAssembly.Single.frontier_region`, and the ends of the leaves are placed on them in
  `GX.PosposSingleAssembly.Single.leaf_joins_circles`, not here; DEC-316 counts `x̄` and `ȳ` in them: the ends are points of `regPiece .bdMinus`, `regPiece .bdPlus`, or an apex.
* **(d) Not here.** That a leaf has no other accumulation point (`GX.PosposLeafClosure.leaf_closure`, on the
  completed surface and on the surgered one); the other de Sitter region; the doubly
  surgered surface; the causality (`GX.PosposCausal.isCausal_region`).
* **(e) Not decided.** Which sign of `λ` is the printed « negative way » (l.2169).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`;
`tendsto_nhds_of_unique_mapClusterPt`, `IsPreconnected.subset_left_of_subset_union`,
`IsPreconnected.intermediate_value`, `mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset`; builds on the strict
`GX.BBS.HSPosposLeafPast`, `GX.BBS.HSPosposLeafCover`, `GX.BBS.HSPosposIso`,
`GX.BBS.HSIsotropicTotal` (and through them `GX.BBS.HSPosposLeafEnds`, `GX.BBS.HSPosposCausal`,
`GX.BBS.HSPosposComplete`); lean-causal's `Causal.Gluing` only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped MatrixGroups

namespace GX

local notation "𝕄" => Causal.Minkowski 2

namespace PosposLeafEvery

open PosposGlue PosposLeaf PosposCausal PosposSurvival PosposLeafEnds PosposLeafPast PosposLeafCover

variable {ζ : ℝ} {u₀ : HS.piece 2 .bdPlus} {P : Causal.Flat.lorentz 2}

/-! ## 1. Rays along a leaf -/

/-- **A future ray from `p`**: `c : [a, b[ → surgered`, off the cut leaf (in `range ι₁`), with
`p →⁺ c t` for every `t` and `c t →⁺ c t′` for `t ≤ t′`. Continuity of `c` is not required. -/
structure FutRay (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀)
    (p : Space hζ hu₀ hP) (c : ℝ → Space hζ hu₀ hP) (a b : ℝ) : Prop where
  lt : a < b
  rel : ∀ t ∈ Ico a b, (surgered hζ hu₀ hP).IsoFutLeafRel 1 p (c t)
  mem : ∀ t ∈ Ico a b, c t ∈ range (Causal.Gluing.ι₁ (j₁ hζ hu₀) (j₂ hζ hu₀ hP))
  mono : ∀ t ∈ Ico a b, ∀ t' ∈ Ico a b, t ≤ t' →
    (surgered hζ hu₀ hP).IsoFutLeafRel 1 (c t) (c t')

/-- **A past ray to `p`**: `c : ]a, b] → surgered`, off the cut leaf (in `range ι₁`), with
`c t →⁺ p` for every `t` and `c t →⁺ c t′` for `t ≤ t′`. Continuity of `c` is not required. -/
structure PastRay (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀)
    (p : Space hζ hu₀ hP) (c : ℝ → Space hζ hu₀ hP) (a b : ℝ) : Prop where
  lt : a < b
  rel : ∀ t ∈ Ioc a b, (surgered hζ hu₀ hP).IsoFutLeafRel 1 (c t) p
  mem : ∀ t ∈ Ioc a b, c t ∈ range (Causal.Gluing.ι₁ (j₁ hζ hu₀) (j₂ hζ hu₀ hP))
  mono : ∀ t ∈ Ioc a b, ∀ t' ∈ Ioc a b, t ≤ t' →
    (surgered hζ hu₀ hP).IsoFutLeafRel 1 (c t) (c t')

section Rays

variable (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀)

variable {hζ hu₀ hP} in
/-- A future ray from `y` is a future ray from every `x →⁺ y`. -/
theorem FutRay.of_rel {x y : Space hζ hu₀ hP} {c : ℝ → Space hζ hu₀ hP} {a b : ℝ}
    (h : FutRay hζ hu₀ hP y c a b) (hxy : (surgered hζ hu₀ hP).IsoFutLeafRel 1 x y) :
    FutRay hζ hu₀ hP x c a b :=
  ⟨h.lt, fun t ht => SingularHSStructure.isoFutLeafRel_trans hxy (h.rel t ht), h.mem, h.mono⟩

variable {hζ hu₀ hP} in
/-- A past ray to `x` is a past ray to every `y` with `x →⁺ y`. -/
theorem PastRay.of_rel {x y : Space hζ hu₀ hP} {c : ℝ → Space hζ hu₀ hP} {a b : ℝ}
    (h : PastRay hζ hu₀ hP x c a b) (hxy : (surgered hζ hu₀ hP).IsoFutLeafRel 1 x y) :
    PastRay hζ hu₀ hP y c a b :=
  ⟨h.lt, fun t ht => SingularHSStructure.isoFutLeafRel_trans (h.rel t ht) hxy, h.mem, h.mono⟩

/-- **The curve over the fixed label `bdPt β`**, read in the surgered surface: `t ↦ ι₁ (π σ_t)`,
`σ_t` the point with labels `bdPt t`, `bdPt β` (the value `d` where `σ_t` is not over the band). -/
def ray (d : Space hζ hu₀ hP) (β t : ℝ) : Space hζ hu₀ hP :=
  bandExt hζ hu₀ hP d (rayNormalize (HS.pole 2) (pairVec β t))

theorem ray_eq (d : Space hζ hu₀ hP) {β t : ℝ} (ht : t ∈ Ioo (β - 1) β)
    (h : InBand ζ u₀ (pairPt (bdPt t) (bdPt β) (bdPt_ne_of_mem ht) : HS 2)) :
    ray hζ hu₀ hP d β t = bandMap hζ hu₀ hP (bandPt h) := by
  rw [ray, ← coe_pairPt_eq ht]
  exact bandExt_of_mem hζ hu₀ hP d h

/-- **The future ray in the band**: from the point with labels `bdPt ta`, `bdPt β`,
`t₀ < ta < β ≤ t₂`, along the leaf, `t ∈ [ta, β[`. -/
theorem futRay_ray {t₀ t₂ : ℝ} (ht₀ : t₀ ∈ Win) (ht₀u : bdPt t₀ = u₀) (ht₂ : t₂ ∈ Win)
    (ht₂u : bdPt t₂ = HS.boost (1 : Fin 2) ζ • u₀) {ta β : ℝ} (h0 : t₀ < ta) (hβ : ta < β)
    (h2 : β ≤ t₂) (hne : bdPt ta ≠ bdPt β)
    (h : InBand ζ u₀ (pairPt (bdPt ta) (bdPt β) hne : HS 2)) (d : Space hζ hu₀ hP) :
    FutRay hζ hu₀ hP (bandMap hζ hu₀ hP (bandPt h)) (ray hζ hu₀ hP d β) ta β := by
  have hIoo : ∀ t ∈ Ico ta β, t ∈ Ioo (β - 1) β := fun t ht =>
    ⟨by linarith [ht₀.1, ht₂.2, ht.1], ht.2⟩
  have hInB : ∀ t (ht : t ∈ Ioo (β - 1) β), ta ≤ t →
      InBand ζ u₀ (pairPt (bdPt t) (bdPt β) (bdPt_ne_of_mem ht) : HS 2) := fun t ht hle =>
    inBand_pairPt ht₀ ht₀u ht₂ ht₂u (by linarith) (lt_of_lt_of_le ht.2 h2) _ _
  have hinc : ∀ t (ht : t ∈ Ico ta β), ∀ t' (ht' : t' ∈ Ico ta β), t ≤ t' →
      (surgered hζ hu₀ hP).IsoFutLeafRel 1 (ray hζ hu₀ hP d β t) (ray hζ hu₀ hP d β t') := by
    intro t ht t' ht' hle
    rw [ray_eq hζ hu₀ hP d (hIoo t ht) (hInB t (hIoo t ht) ht.1),
      ray_eq hζ hu₀ hP d (hIoo t' ht') (hInB t' (hIoo t' ht') ht'.1)]
    exact rel_band_leaf hζ hu₀ hP (hIoo t ht) (hIoo t' ht') hle
      (fun t'' ht'' h' => hInB t'' h' (le_trans ht.1 ht''.1)) _ _
  have ha : ta ∈ Ico ta β := ⟨le_rfl, hβ⟩
  refine ⟨hβ, fun t ht => ?_, fun t ht => ?_, hinc⟩
  · have := hinc ta ha t ht ht.1
    rwa [ray_eq hζ hu₀ hP d (hIoo ta ha) h] at this
  · rw [ray_eq hζ hu₀ hP d (hIoo t ht) (hInB t (hIoo t ht) ht.1)]; exact ⟨_, rfl⟩

/-- **The past ray in the band**: to the point with labels `bdPt tb`, `bdPt β`,
`t₀ ≤ β − 1 < tb < t₂`, along the leaf, `t ∈ ]β − 1, tb]`. -/
theorem pastRay_ray {t₀ t₂ : ℝ} (ht₀ : t₀ ∈ Win) (ht₀u : bdPt t₀ = u₀) (ht₂ : t₂ ∈ Win)
    (ht₂u : bdPt t₂ = HS.boost (1 : Fin 2) ζ • u₀) {tb β : ℝ} (h0 : t₀ ≤ β - 1) (hβ : β - 1 < tb)
    (h2 : tb < t₂) (hne : bdPt tb ≠ bdPt β)
    (h : InBand ζ u₀ (pairPt (bdPt tb) (bdPt β) hne : HS 2)) (d : Space hζ hu₀ hP) :
    PastRay hζ hu₀ hP (bandMap hζ hu₀ hP (bandPt h)) (ray hζ hu₀ hP d β) (β - 1) tb := by
  have hIoo : ∀ t ∈ Ioc (β - 1) tb, t ∈ Ioo (β - 1) β := fun t ht =>
    ⟨ht.1, by linarith [ht₀.1, ht₂.2, ht.2]⟩
  have hInB : ∀ t (ht : t ∈ Ioo (β - 1) β), t ≤ tb →
      InBand ζ u₀ (pairPt (bdPt t) (bdPt β) (bdPt_ne_of_mem ht) : HS 2) := fun t ht hle =>
    inBand_pairPt ht₀ ht₀u ht₂ ht₂u (lt_of_le_of_lt h0 ht.1) (by linarith) _ _
  have hinc : ∀ t (ht : t ∈ Ioc (β - 1) tb), ∀ t' (ht' : t' ∈ Ioc (β - 1) tb), t ≤ t' →
      (surgered hζ hu₀ hP).IsoFutLeafRel 1 (ray hζ hu₀ hP d β t) (ray hζ hu₀ hP d β t') := by
    intro t ht t' ht' hle
    rw [ray_eq hζ hu₀ hP d (hIoo t ht) (hInB t (hIoo t ht) ht.2),
      ray_eq hζ hu₀ hP d (hIoo t' ht') (hInB t' (hIoo t' ht') ht'.2)]
    exact rel_band_leaf hζ hu₀ hP (hIoo t ht) (hIoo t' ht') hle
      (fun t'' ht'' h' => hInB t'' h' (le_trans ht''.2 ht'.2)) _ _
  have hb : tb ∈ Ioc (β - 1) tb := ⟨hβ, le_rfl⟩
  refine ⟨hβ, fun t ht => ?_, fun t ht => ?_, hinc⟩
  · have := hinc t ht tb hb ht.2
    rwa [ray_eq hζ hu₀ hP d (hIoo tb hb) h] at this
  · rw [ray_eq hζ hu₀ hP d (hIoo t ht) (hInB t (hIoo t ht) ht.2)]; exact ⟨_, rfl⟩

/-- `ι₁ ∘ π` carries the photons over the band to photons of the same sign. -/
theorem bandMap_mem_regPiece {σ : HS 2} (h : InBand ζ u₀ σ) {k : HSPiece} (hσ : σ ∈ HS.piece 2 k) :
    bandMap hζ hu₀ hP (bandPt h) ∈ (surgered hζ hu₀ hP).regPiece k := by
  obtain ⟨ψ, hz, hψ, hiso⟩ := exists_isIso_bandMap hζ hu₀ hP (bandPt h)
  rw [← hψ]
  refine mem_regPiece_of_isIso hiso hz ⟨(hsTorusChart ζ (bandPt h : HSTorus ζ)).subtypeRestr
    (s := band ζ u₀) ⟨bandPt h⟩, ⟨_, hsTorusChart_mem ζ _, _, rfl⟩, ?_, hσ⟩
  rw [OpenPartialHomeomorph.subtypeRestr_source, hsTorusChart_source]; trivial

/-- The future ray over `bdPt β` converges to the photon `ι₁ (π (bdPt β))` when that photon is over
the band. -/
theorem tendsto_ray_photon (d : Space hζ hu₀ hP) {β : ℝ}
    (h : InBand ζ u₀ ((bdPt β : HS.piece 2 .bdPlus) : HS 2)) :
    Tendsto (ray hζ hu₀ hP d β) (𝓝[<] β) (𝓝 (bandMap hζ hu₀ hP (bandPt h))) := by
  have h3 := (continuousAt_bandExt hζ hu₀ hP d h).tendsto.comp (tendsto_pairVec β)
  rw [bandExt_of_mem hζ hu₀ hP d h] at h3
  exact h3.mono_left nhdsWithin_le_nhds

/-- The past ray over `bdPt β` comes from the photon `ι₁ (π (−bdPt β))` when that photon is over the
band. -/
theorem tendsto_ray_photon_past (d : Space hζ hu₀ hP) {β : ℝ}
    (h : InBand ζ u₀ (-((bdPt β : HS.piece 2 .bdPlus) : HS 2))) :
    Tendsto (ray hζ hu₀ hP d β) (𝓝[>] (β - 1)) (𝓝 (bandMap hζ hu₀ hP (bandPt h))) := by
  have h3 := (continuousAt_bandExt hζ hu₀ hP d h).tendsto.comp (tendsto_pairVec_sub_one β)
  rw [bandExt_of_mem hζ hu₀ hP d h] at h3
  exact h3.mono_left nhdsWithin_le_nhds

/-! ## 2. The two ends of a point: the predicates -/

/-- **The future `1`-leaf from `p` runs to the photon `q`**: along a future ray from `p`. -/
def RunsTo (p q : Space hζ hu₀ hP) : Prop :=
  ∃ (c : ℝ → Space hζ hu₀ hP) (a b : ℝ), FutRay hζ hu₀ hP p c a b ∧ Tendsto c (𝓝[<] b) (𝓝 q)

/-- **The past `1`-leaf from `p` runs to the photon `q`**: along a past ray to `p`. -/
def ComesFrom (p q : Space hζ hu₀ hP) : Prop :=
  ∃ (c : ℝ → Space hζ hu₀ hP) (a b : ℝ), PastRay hζ hu₀ hP p c a b ∧ Tendsto c (𝓝[>] a) (𝓝 q)

/-- **The exceptional future ray**: a future ray from `p` over the fixed label `B_ζ u₀ = bdPt t₂`,
with moving label increasing to `t₂`. -/
def FutExc (p : Space hζ hu₀ hP) : Prop :=
  ∃ t₀ t₂ ta : ℝ, t₀ ∈ Win ∧ bdPt t₀ = u₀ ∧ t₂ ∈ Win ∧ bdPt t₂ = HS.boost (1 : Fin 2) ζ • u₀ ∧
    t₀ < ta ∧ ta < t₂ ∧ ∀ d, FutRay hζ hu₀ hP p (ray hζ hu₀ hP d t₂) ta t₂

/-- **The exceptional past ray**: a past ray to `p` over the fixed label `u₀ = bdPt (t₀ + 1)`, with
moving label decreasing to `t₀`. -/
def PastExc (p : Space hζ hu₀ hP) : Prop :=
  ∃ t₀ t₂ tb : ℝ, t₀ ∈ Win ∧ bdPt t₀ = u₀ ∧ t₂ ∈ Win ∧ bdPt t₂ = HS.boost (1 : Fin 2) ζ • u₀ ∧
    t₀ < tb ∧ tb < t₂ ∧ ∀ d, PastRay hζ hu₀ hP p (ray hζ hu₀ hP d (t₀ + 1)) t₀ tb

variable {hζ hu₀ hP} in
theorem RunsTo.of_rel {x y q : Space hζ hu₀ hP} (h : RunsTo hζ hu₀ hP y q)
    (hxy : (surgered hζ hu₀ hP).IsoFutLeafRel 1 x y) : RunsTo hζ hu₀ hP x q := by
  obtain ⟨c, a, b, hc, hT⟩ := h
  exact ⟨c, a, b, hc.of_rel hxy, hT⟩

variable {hζ hu₀ hP} in
theorem ComesFrom.of_rel {x y q : Space hζ hu₀ hP} (h : ComesFrom hζ hu₀ hP x q)
    (hxy : (surgered hζ hu₀ hP).IsoFutLeafRel 1 x y) : ComesFrom hζ hu₀ hP y q := by
  obtain ⟨c, a, b, hc, hT⟩ := h
  exact ⟨c, a, b, hc.of_rel hxy, hT⟩

variable {hζ hu₀ hP} in
theorem FutExc.of_rel {x y : Space hζ hu₀ hP} (h : FutExc hζ hu₀ hP y)
    (hxy : (surgered hζ hu₀ hP).IsoFutLeafRel 1 x y) : FutExc hζ hu₀ hP x := by
  obtain ⟨t₀, t₂, ta, h1, h2, h3, h4, h5, h6, h⟩ := h
  exact ⟨t₀, t₂, ta, h1, h2, h3, h4, h5, h6, fun d => (h d).of_rel hxy⟩

variable {hζ hu₀ hP} in
theorem PastExc.of_rel {x y : Space hζ hu₀ hP} (h : PastExc hζ hu₀ hP x)
    (hxy : (surgered hζ hu₀ hP).IsoFutLeafRel 1 x y) : PastExc hζ hu₀ hP y := by
  obtain ⟨t₀, t₂, tb, h1, h2, h3, h4, h5, h6, h⟩ := h
  exact ⟨t₀, t₂, tb, h1, h2, h3, h4, h5, h6, fun d => (h d).of_rel hxy⟩

/-! ## 3. The points of the band whose leaf goes directly to its end -/

include hu₀ in
/-- A photon of the exit arc, off its two ends, is over the band. -/
theorem inBand_of_exitArc {b : HS.piece 2 .bdPlus} (hb : (b : HS 2) ∈ exitArc ζ u₀) (h0 : b ≠ u₀)
    (h2 : b ≠ HS.boost (1 : Fin 2) ζ • u₀) : InBand ζ u₀ (b : HS 2) := by
  obtain ⟨hc, hX, hF1, hF2⟩ := hb
  obtain ⟨hXB, hFB⟩ := boost_smul_u₀ (ζ := ζ) hu₀
  have key : ∀ w : HS.piece 2 .bdPlus, 0 < hsTorusX (w : HS 2) →
      hsTorusF (b : HS 2) = hsTorusF (w : HS 2) → b = w := by
    intro w hw he
    obtain ⟨s, hs, hsu⟩ := PosposLeaf.exists_window hX
    obtain ⟨t, ht, htu⟩ := PosposLeaf.exists_window hw
    rw [← hsu, ← htu, (window_bdPt hs).2, (window_bdPt ht).2] at he
    rw [← hsu, ← htu, strictMonoOn_angF.injOn hs ht he]
  refine ⟨(mem_hsTorusOmega_iff_of_mem_closedDS hc).2 hX.ne', lt_of_le_of_ne hF1 fun h => ?_,
    lt_of_le_of_ne hF2 fun h => ?_⟩
  · exact h0 (key u₀ hu₀ h.symm)
  · exact h2 (key _ hXB (h.trans hFB.symm))

/-- **A point of the band whose fixed label `b` is on the exit arc, ahead of it (`F σ < F b`)**: its
future `1`-leaf runs directly to the photon `ι₁ (π b)` of `regPiece .bdPlus`, or `b = B_ζ u₀` and the
future ray is the exceptional one. -/
theorem band_future {σ : HS.piece 2 .deSitter} (hX : 0 < hsTorusX (σ : HS 2))
    (h : InBand ζ u₀ (σ : HS 2))
    (hb : ((dsLabel (-1) neg_one_sq σ : HS.piece 2 .bdPlus) : HS 2) ∈ exitArc ζ u₀)
    (hlt : hsTorusF (σ : HS 2) <
      hsTorusF ((dsLabel (-1) neg_one_sq σ : HS.piece 2 .bdPlus) : HS 2)) :
    (∃ hq : InBand ζ u₀ ((dsLabel (-1) neg_one_sq σ : HS.piece 2 .bdPlus) : HS 2),
      bandMap hζ hu₀ hP (bandPt hq) ∈ (surgered hζ hu₀ hP).regPiece .bdPlus ∧
      RunsTo hζ hu₀ hP (bandMap hζ hu₀ hP (bandPt h)) (bandMap hζ hu₀ hP (bandPt hq))) ∨
    (dsLabel (-1) neg_one_sq σ = HS.boost (1 : Fin 2) ζ • u₀ ∧
      FutExc hζ hu₀ hP (bandMap hζ hu₀ hP (bandPt h))) := by
  obtain ⟨t₀, ht₀, t₂, ht₂, t, β, ht₀u, ht₂u, h0, h2, htβ, hβt, hβu, hF, hne, hσ⟩ :=
    exists_angles hu₀ hX h
  have hmono := strictMonoOn_angF
  have htw : t ∈ Win := ⟨by linarith [ht₀.1], by linarith [ht₂.2]⟩
  have hF₀ : angF t₀ = hsTorusF (u₀ : HS 2) := by rw [← (window_bdPt ht₀).2, ht₀u]
  have hF₂ : angF t₂ = hsTorusF (u₀ : HS 2) + 2 * ζ := by
    rw [← (window_bdPt ht₂).2, ht₂u, (boost_smul_u₀ (ζ := ζ) hu₀).2]
  -- the lifted angle `β` lies in the window
  obtain ⟨s, hs, hsu⟩ := PosposLeaf.exists_window hb.2.1
  have hFs : hsTorusF ((dsLabel (-1) neg_one_sq σ : HS.piece 2 .bdPlus) : HS 2) = angF s := by
    rw [← hsu, (window_bdPt hs).2]
  have hts : t < s := (hmono.lt_iff_lt htw hs).1 (by rw [← hF, ← hFs]; exact hlt)
  have hsβ : s = β := eq_of_bdPt_eq (hsu.trans hβu) (by linarith) (by linarith [hs.2, htw.1])
  subst hsβ
  have hs2 : s ≤ t₂ := (hmono.le_iff_le hs ht₂).1 (by rw [← hFs, hF₂]; exact hb.2.2.2)
  subst hσ
  have hray := futRay_ray hζ hu₀ hP ht₀ ht₀u ht₂ ht₂u h0 htβ hs2 hne h
  rcases hs2.lt_or_eq with hlt2 | rfl
  · left
    have hq : InBand ζ u₀ ((bdPt s : HS.piece 2 .bdPlus) : HS 2) := by
      refine inBand_of_exitArc hu₀ (by rw [← hβu]; exact hb) (fun e => ?_) (fun e => ?_)
      · have := eq_of_bdPt_eq (e.trans ht₀u.symm) (by linarith) (by linarith [hs.2, ht₀.1])
        linarith
      · have := eq_of_bdPt_eq (e.trans ht₂u.symm) (by linarith [hs.1, ht₂.2]) (by linarith)
        linarith
    refine ⟨by rw [hβu]; exact hq, ?_⟩
    have e : bandMap hζ hu₀ hP (bandPt (show InBand ζ u₀ ((dsLabel (-1) neg_one_sq
        (pairPt (bdPt t) (bdPt s) hne) : HS.piece 2 .bdPlus) : HS 2) by rw [hβu]; exact hq)) =
        bandMap hζ hu₀ hP (bandPt hq) := bandMap_congr hζ hu₀ hP _ _ (congrArg Subtype.val hβu)
    rw [e]
    exact ⟨bandMap_mem_regPiece hζ hu₀ hP hq (bdPt s).2, _, _, _, hray (bandMap hζ hu₀ hP (bandPt h)),
      tendsto_ray_photon hζ hu₀ hP _ hq⟩
  · exact Or.inr ⟨hβu.trans ht₂u, t₀, s, t, ht₀, ht₀u, ht₂, ht₂u, h0, h2, hray⟩

/-- **A point of the band whose fixed label `b` is on the exit arc, behind it (`F b < F σ`)**: its
past `1`-leaf comes directly from the photon `ι₁ (π (−b))` of `regPiece .bdMinus`, or `b = u₀` and
the past ray is the exceptional one. -/
theorem band_past {σ : HS.piece 2 .deSitter} (hX : 0 < hsTorusX (σ : HS 2))
    (h : InBand ζ u₀ (σ : HS 2))
    (hb : ((dsLabel (-1) neg_one_sq σ : HS.piece 2 .bdPlus) : HS 2) ∈ exitArc ζ u₀)
    (hlt : hsTorusF ((dsLabel (-1) neg_one_sq σ : HS.piece 2 .bdPlus) : HS 2) <
      hsTorusF (σ : HS 2)) :
    (∃ hq : InBand ζ u₀ (-((dsLabel (-1) neg_one_sq σ : HS.piece 2 .bdPlus) : HS 2)),
      bandMap hζ hu₀ hP (bandPt hq) ∈ (surgered hζ hu₀ hP).regPiece .bdMinus ∧
      ComesFrom hζ hu₀ hP (bandMap hζ hu₀ hP (bandPt h)) (bandMap hζ hu₀ hP (bandPt hq))) ∨
    (dsLabel (-1) neg_one_sq σ = u₀ ∧ PastExc hζ hu₀ hP (bandMap hζ hu₀ hP (bandPt h))) := by
  obtain ⟨t₀, ht₀, t₂, ht₂, t, β, ht₀u, ht₂u, h0, h2, htβ, hβt, hβu, hF, hne, hσ⟩ :=
    exists_angles hu₀ hX h
  have hmono := strictMonoOn_angF
  have htw : t ∈ Win := ⟨by linarith [ht₀.1], by linarith [ht₂.2]⟩
  have hF₀ : angF t₀ = hsTorusF (u₀ : HS 2) := by rw [← (window_bdPt ht₀).2, ht₀u]
  -- the lifted angle `β − 1` lies in the window
  obtain ⟨s, hs, hsu⟩ := PosposLeaf.exists_window hb.2.1
  have hFs : hsTorusF ((dsLabel (-1) neg_one_sq σ : HS.piece 2 .bdPlus) : HS 2) = angF s := by
    rw [← hsu, (window_bdPt hs).2]
  have hts : s < t := (hmono.lt_iff_lt hs htw).1 (by rw [← hF, ← hFs]; exact hlt)
  have hβ1 : bdPt (β - 1) = bdPt β := bdPt_eq_bdPt_iff.2 ⟨-1, by push_cast; ring⟩
  have hsβ : s = β - 1 := eq_of_bdPt_eq (hsu.trans (hβu.trans hβ1.symm)) (by linarith [hs.1, htw.2])
    (by linarith)
  obtain rfl : β = s + 1 := by linarith
  have hs0 : t₀ ≤ s := (hmono.le_iff_le ht₀ hs).1 (by rw [← hFs, hF₀]; exact hb.2.2.1)
  subst hσ
  have hray := pastRay_ray hζ hu₀ hP ht₀ ht₀u ht₂ ht₂u (tb := t) (β := s + 1) (by linarith)
    (by linarith) h2 hne h
  rcases hs0.lt_or_eq with hlt0 | rfl
  · left
    have hq' : InBand ζ u₀ ((bdPt (s + 1) : HS.piece 2 .bdPlus) : HS 2) := by
      refine inBand_of_exitArc hu₀ (by rw [← hβu]; exact hb) (fun e => ?_) (fun e => ?_)
      · have := eq_of_bdPt_eq ((hβ1.trans e).trans ht₀u.symm) (by linarith)
          (by linarith [hs.2, ht₀.1])
        linarith
      · have := eq_of_bdPt_eq ((hβ1.trans e).trans ht₂u.symm) (by linarith [hs.1, ht₂.2])
          (by linarith)
        linarith
    have hq := inBand_neg hq'
    refine ⟨by rw [hβu]; exact hq, ?_⟩
    have e : bandMap hζ hu₀ hP (bandPt (show InBand ζ u₀ (-((dsLabel (-1) neg_one_sq
        (pairPt (bdPt t) (bdPt (s + 1)) hne) : HS.piece 2 .bdPlus) : HS 2)) by
          rw [hβu]; exact hq)) =
        bandMap hζ hu₀ hP (bandPt hq) :=
      bandMap_congr hζ hu₀ hP _ _ (congrArg (fun x : HS.piece 2 .bdPlus => -(x : HS 2)) hβu)
    rw [e]
    exact ⟨bandMap_mem_regPiece hζ hu₀ hP hq (HS.neg_mem_bdMinus_iff.2 (bdPt (s + 1)).2), _, _, _,
      hray (bandMap hζ hu₀ hP (bandPt h)), tendsto_ray_photon_past hζ hu₀ hP _ hq⟩
  · refine Or.inr ⟨by rw [hβu, ← hβ1, add_sub_cancel_right, ht₀u], t₀, t₂, t, ht₀, ht₀u, ht₂, ht₂u,
      h0, h2, fun d => ?_⟩
    have := hray d
    rwa [add_sub_cancel_right] at this

/-- **From a cut-leaf point whose twisted label is `B_ζ u₀`**, the exceptional future ray. -/
theorem cutLeaf_futExc {w : HS.piece 2 .bdPlus} (hw : w ≠ u₀)
    (he : P • w = HS.boost (1 : Fin 2) ζ • u₀) :
    FutExc hζ hu₀ hP (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP w hw)) := by
  obtain ⟨t₀, ht₀, ht₀u⟩ := PosposLeaf.exists_window hu₀
  obtain ⟨hX2, hF2⟩ := boost_smul_u₀ (ζ := ζ) hu₀
  obtain ⟨t₂, ht₂, ht₂u⟩ := PosposLeaf.exists_window hX2
  have h02 : t₀ < t₂ := (strictMonoOn_angF.lt_iff_lt ht₀ ht₂).1 (by
    rw [← (window_bdPt ht₀).2, ← (window_bdPt ht₂).2, ht₀u, ht₂u, hF2]; linarith)
  obtain ⟨c, hc0, hc2⟩ := exists_between h02
  obtain ⟨ta, -, hta0, htac, hβa, ha, hrel⟩ := leaf_to_band_lt hζ hu₀ hP hw ht₀ ht₀u
    (c := c) (β := t₂) ⟨by linarith [ht₀.1], by linarith [ht₂.2]⟩ hc0 hc2
    (by linarith [ht₀.1, ht₂.2]) (he.trans ht₂u.symm)
  exact ⟨t₀, t₂, ta, ht₀, ht₀u, ht₂, ht₂u, hta0, by linarith, fun d =>
    (futRay_ray hζ hu₀ hP ht₀ ht₀u ht₂ ht₂u hta0 (by linarith) le_rfl _ ha d).of_rel hrel⟩

/-- **To a cut-leaf point whose label `w` has `B_ζ w = u₀`**, the exceptional past ray. -/
theorem cutLeaf_pastExc {w : HS.piece 2 .bdPlus} (hw : w ≠ u₀)
    (he : HS.boost (1 : Fin 2) ζ • w = u₀) :
    PastExc hζ hu₀ hP (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP w hw)) := by
  obtain ⟨t₀, ht₀, ht₀u⟩ := PosposLeaf.exists_window hu₀
  have hF₀ : angF t₀ = hsTorusF (u₀ : HS 2) := by rw [← (window_bdPt ht₀).2, ht₀u]
  obtain ⟨hX2, hF2⟩ := boost_smul_u₀ (ζ := ζ) hu₀
  obtain ⟨t₂, ht₂, ht₂u⟩ := PosposLeaf.exists_window hX2
  have hF₂ : angF t₂ = hsTorusF (u₀ : HS 2) + 2 * ζ := by rw [← (window_bdPt ht₂).2, ht₂u, hF2]
  have hmono := strictMonoOn_angF
  have h02 : t₀ < t₂ := (hmono.lt_iff_lt ht₀ ht₂).1 (by rw [hF₀, hF₂]; linarith)
  obtain ⟨tb, htb, htbF⟩ := intermediate_value_Ioo h02.le
    (continuousOn_angF.mono fun x hx => ⟨by linarith [ht₀.1, hx.1], by linarith [ht₂.2, hx.2]⟩)
    (show hsTorusF (u₀ : HS 2) + 3 / 2 * ζ ∈ Ioo (angF t₀) (angF t₂) from
      ⟨by rw [hF₀]; linarith, by rw [hF₂]; linarith⟩)
  have htbw : tb ∈ Win := ⟨by linarith [ht₀.1, htb.1], by linarith [ht₂.2, htb.2]⟩
  have hβb : tb ∈ Ioo (t₀ + 1 - 1) (t₀ + 1) := ⟨by linarith [htb.1], by linarith [htbw.2, ht₀.1]⟩
  have hb := inBand_pairPt ht₀ ht₀u ht₂ ht₂u htb.1 htb.2 (bdPt (t₀ + 1)) (bdPt_ne_of_mem hβb)
  have hrel := band_to_leaf hζ hu₀ hP hw (β := t₀ + 1) (tb := tb) (by rwa [add_sub_cancel_right])
    (by rw [he, ← ht₀u]; exact bdPt_eq_bdPt_iff.2 ⟨-1, by push_cast; ring⟩) htbw hβb
    (by rw [htbF]; linarith) (by rw [htbF]; linarith) hb
  refine ⟨t₀, t₂, tb, ht₀, ht₀u, ht₂, ht₂u, htb.1, htb.2, fun d => ?_⟩
  have := (pastRay_ray hζ hu₀ hP ht₀ ht₀u ht₂ ht₂u (β := t₀ + 1) (by linarith) hβb.1 htb.2 _ hb
    d).of_rel hrel
  rwa [add_sub_cancel_right] at this

end Rays

/-! ## 4. Every leaf of the region, for `λ < −tanh(ζ/4)` -/

section Every

variable (hζ : 0 < ζ) (l : ℝ)

/-- The point `ℓpt v` of the cut leaf of `Surf hζ λ` with fixed label `v ≠ u₀`. -/
abbrev cutPt (v : HS.piece 2 .bdPlus) (hv : v ≠ baseU) : Sp hζ l :=
  i₂ hζ l (ℓV hζ hsTorusX_baseU (parab_smul_baseU l) v hv)

/-- **The future end is a photon**: the future `1`-leaf from `p` runs to a point of
`regPiece .bdPlus`. -/
def FutPhoton (p : Sp hζ l) : Prop :=
  ∃ q ∈ (Surf hζ l).regPiece .bdPlus, RunsTo hζ hsTorusX_baseU (parab_smul_baseU l) p q

/-- **The past end is a photon**: the past `1`-leaf from `p` runs to a point of
`regPiece .bdMinus`. -/
def PastPhoton (p : Sp hζ l) : Prop :=
  ∃ q ∈ (Surf hζ l).regPiece .bdMinus, ComesFrom hζ hsTorusX_baseU (parab_smul_baseU l) p q

/-- **The leaf of `p` is exceptional in the future**: it passes the point `ℓpt w` of the cut leaf
with twisted label `P_λ w = B_ζ u₀`, after `p` or before `p`. -/
def FutExceptional (p : Sp hζ l) : Prop :=
  ∃ w, ∃ hw : w ≠ baseU, PosposGlue.parab l • w = HS.boost (1 : Fin 2) ζ • baseU ∧
    ((Surf hζ l).IsoFutLeafRel 1 p (cutPt hζ l w hw) ∨
      (Surf hζ l).IsoFutLeafRel 1 (cutPt hζ l w hw) p)

/-- **The leaf of `p` is exceptional in the past**: it passes the point `ℓpt w` of the cut leaf with
`B_ζ w = u₀`, before `p` or after `p`. -/
def PastExceptional (p : Sp hζ l) : Prop :=
  ∃ w, ∃ hw : w ≠ baseU, HS.boost (1 : Fin 2) ζ • w = baseU ∧
    ((Surf hζ l).IsoFutLeafRel 1 (cutPt hζ l w hw) p ∨
      (Surf hζ l).IsoFutLeafRel 1 p (cutPt hζ l w hw))

variable {l}

/-- The future end from a point of the cut leaf. -/
theorem cutPt_future (hl : l < -Real.tanh (ζ / 4)) {v : HS.piece 2 .bdPlus} (hv : v ≠ baseU) :
    FutPhoton hζ l (cutPt hζ l v hv) ∨ ∃ w, ∃ hw : w ≠ baseU,
      PosposGlue.parab l • w = HS.boost (1 : Fin 2) ζ • baseU ∧
      (Surf hζ l).IsoFutLeafRel 1 (cutPt hζ l v hv) (cutPt hζ l w hw) := by
  obtain ⟨n, hlt, hn⟩ := exists_first_exit hζ hl v
  obtain ⟨hn', hrel⟩ := iterate_leafReturn hζ hsTorusX_baseU (parab_smul_baseU l) hv n hlt
  by_cases hend : PosposGlue.parab l • labelSeq ζ (PosposGlue.parab l) v n =
      HS.boost (1 : Fin 2) ζ • baseU
  · exact Or.inr ⟨_, hn', hend, hrel⟩
  · obtain ⟨h, hreg, c, a, b, hab, hc, hm, hT⟩ :=
      photon_end hζ hsTorusX_baseU (parab_smul_baseU l) hn' hn hend
    have hray : FutRay hζ hsTorusX_baseU (parab_smul_baseU l) (cutPt hζ l _ hn') c a b :=
      ⟨hab, fun t ht => (hc t ht).1, fun t ht => (hc t ht).2, hm⟩
    exact Or.inl ⟨_, hreg, c, a, b, hray.of_rel hrel, hT⟩

/-- The past end from a point of the cut leaf. -/
theorem cutPt_past (hl : l < -Real.tanh (ζ / 4)) {v : HS.piece 2 .bdPlus} (hv : v ≠ baseU) :
    PastPhoton hζ l (cutPt hζ l v hv) ∨ ∃ w, ∃ hw : w ≠ baseU,
      HS.boost (1 : Fin 2) ζ • w = baseU ∧
      (Surf hζ l).IsoFutLeafRel 1 (cutPt hζ l w hw) (cutPt hζ l v hv) := by
  obtain ⟨n, -, -, hn', hrel, hend | ⟨h, hreg, c, a, b, hab, hc, hm, hT⟩⟩ := leafEnds_past hζ hl hv
  · exact Or.inr ⟨_, hn', hend, hrel⟩
  · exact Or.inl ⟨_, hreg, c, a, b, ⟨hab, fun t ht => (hc t ht).1, fun t ht => (hc t ht).2, hm⟩, hT⟩

/-- **The future end of every leaf, with the exceptional ray** (`λ < −tanh(ζ/4)`, every
`p ∈ region hζ λ`): the future `1`-leaf from `p` runs to a photon of `regPiece .bdPlus`, or the leaf
of `p` is exceptional in the future, and then the exceptional ray starts from `p`. -/
theorem region_future (hl : l < -Real.tanh (ζ / 4)) {p : Sp hζ l} (hp : p ∈ region hζ l) :
    FutPhoton hζ l p ∨
      (FutExceptional hζ l p ∧ FutExc hζ hsTorusX_baseU (parab_smul_baseU l) p) := by
  have key : ∀ {v : HS.piece 2 .bdPlus} (hv : v ≠ baseU),
      (Surf hζ l).IsoFutLeafRel 1 p (cutPt hζ l v hv) → FutPhoton hζ l p ∨
        (FutExceptional hζ l p ∧ FutExc hζ hsTorusX_baseU (parab_smul_baseU l) p) := by
    intro v hv hpv
    rcases cutPt_future hζ hl hv with ⟨q, hq, h⟩ | ⟨w, hw, he, h⟩
    · exact Or.inl ⟨q, hq, h.of_rel hpv⟩
    · have hpw := SingularHSStructure.isoFutLeafRel_trans hpv h
      exact Or.inr ⟨⟨w, hw, he, Or.inl hpw⟩,
        (cutLeaf_futExc hζ hsTorusX_baseU (parab_smul_baseU l) hw he).of_rel hpw⟩
  rw [region_eq_dsBand] at hp
  rcases dsBand_cases hζ hsTorusX_baseU (parab_smul_baseU l) hp with
    ⟨v, hv, rfl⟩ | ⟨σ, hd, hX, h, rfl⟩
  · exact key hv (cutLeaf_rel_refl hζ hsTorusX_baseU (parab_smul_baseU l) hv)
  · by_cases hb : ((dsLabel (-1) neg_one_sq ⟨σ, hd⟩ : HS.piece 2 .bdPlus) : HS 2) ∈
        exitArc ζ baseU ∧
        hsTorusF σ < hsTorusF ((dsLabel (-1) neg_one_sq ⟨σ, hd⟩ : HS.piece 2 .bdPlus) : HS 2)
    · rcases band_future hζ hsTorusX_baseU (parab_smul_baseU l) (σ := ⟨σ, hd⟩) hX h hb.1 hb.2 with
        ⟨hq, hreg, hr⟩ | ⟨he, hr⟩
      · exact Or.inl ⟨_, hreg, hr⟩
      · obtain ⟨hv, hrel⟩ := band_from_cutLeaf hζ hsTorusX_baseU (parab_smul_baseU l)
          (σ := ⟨σ, hd⟩) hX h fun _ => hb.2
        exact Or.inr ⟨⟨_, hv, by rw [smul_inv_smul, he], Or.inr hrel⟩, hr⟩
    · obtain ⟨hv, hrel⟩ := band_to_cutLeaf hζ hsTorusX_baseU (parab_smul_baseU l)
        (σ := ⟨σ, hd⟩) hX h fun hb' => lt_of_le_of_ne (not_lt.1 fun hlt => hb ⟨hb', hlt⟩)
          (F_label_ne (σ := ⟨σ, hd⟩) hsTorusX_baseU hX h hb'.2.1)
      exact key hv hrel

/-- **The past end of every leaf, with the exceptional ray** (`λ < −tanh(ζ/4)`, every
`p ∈ region hζ λ`): the past `1`-leaf from `p` comes from a photon of `regPiece .bdMinus`, or the
leaf of `p` is exceptional in the past, and then the exceptional ray ends at `p`. -/
theorem region_past (hl : l < -Real.tanh (ζ / 4)) {p : Sp hζ l} (hp : p ∈ region hζ l) :
    PastPhoton hζ l p ∨
      (PastExceptional hζ l p ∧ PastExc hζ hsTorusX_baseU (parab_smul_baseU l) p) := by
  have key : ∀ {v : HS.piece 2 .bdPlus} (hv : v ≠ baseU),
      (Surf hζ l).IsoFutLeafRel 1 (cutPt hζ l v hv) p → PastPhoton hζ l p ∨
        (PastExceptional hζ l p ∧ PastExc hζ hsTorusX_baseU (parab_smul_baseU l) p) := by
    intro v hv hvp
    rcases cutPt_past hζ hl hv with ⟨q, hq, h⟩ | ⟨w, hw, he, h⟩
    · exact Or.inl ⟨q, hq, h.of_rel hvp⟩
    · have hwp := SingularHSStructure.isoFutLeafRel_trans h hvp
      exact Or.inr ⟨⟨w, hw, he, Or.inl hwp⟩,
        (cutLeaf_pastExc hζ hsTorusX_baseU (parab_smul_baseU l) hw he).of_rel hwp⟩
  rw [region_eq_dsBand] at hp
  rcases dsBand_cases hζ hsTorusX_baseU (parab_smul_baseU l) hp with
    ⟨v, hv, rfl⟩ | ⟨σ, hd, hX, h, rfl⟩
  · exact key hv (cutLeaf_rel_refl hζ hsTorusX_baseU (parab_smul_baseU l) hv)
  · by_cases hb : ((dsLabel (-1) neg_one_sq ⟨σ, hd⟩ : HS.piece 2 .bdPlus) : HS 2) ∈
        exitArc ζ baseU ∧
        hsTorusF ((dsLabel (-1) neg_one_sq ⟨σ, hd⟩ : HS.piece 2 .bdPlus) : HS 2) < hsTorusF σ
    · rcases band_past hζ hsTorusX_baseU (parab_smul_baseU l) (σ := ⟨σ, hd⟩) hX h hb.1 hb.2 with
        ⟨hq, hreg, hr⟩ | ⟨he, hr⟩
      · exact Or.inl ⟨_, hreg, hr⟩
      · obtain ⟨hv, hrel⟩ := band_to_cutLeaf hζ hsTorusX_baseU (parab_smul_baseU l)
          (σ := ⟨σ, hd⟩) hX h fun _ => hb.2
        exact Or.inr ⟨⟨_, hv, by rw [smul_inv_smul, he], Or.inr hrel⟩, hr⟩
    · obtain ⟨hv, hrel⟩ := band_from_cutLeaf hζ hsTorusX_baseU (parab_smul_baseU l)
        (σ := ⟨σ, hd⟩) hX h fun hb' => lt_of_le_of_ne (not_lt.1 fun hlt => hb ⟨hb', hlt⟩)
          (F_label_ne (σ := ⟨σ, hd⟩) hsTorusX_baseU hX h hb'.2.1).symm
      exact key hv hrel

end Every

/-! ## 5. The exceptional rays end at the apices of the completed surface -/

section Apex

open PosposComplete PosposLink PosposIso

/-- `pairVec t₀ t = cos s · u₀ + sin s · w₀` with `s = π (t₀ − t)`: the points with fixed label
`u₀ = bdPt t₀` lie on one segment `𝔢(v)` of `x = −u₀`. -/
theorem exists_apexDir {t₀ : ℝ} (ht₀u : bdPt t₀ = baseU) :
    ∃ w₀ : 𝕄, tpMk xPt w₀ ≠ 0 ∧
      ∀ t : ℝ, pairVec t₀ t = arcVec xPt w₀ (Real.pi - Real.pi * (t₀ - t)) := by
  have hu : ((xPt : HS 2) : 𝕄) =
      mink3 (-1) (-Real.cos (2 * Real.pi * t₀)) (-Real.sin (2 * Real.pi * t₀)) := by
    rw [xPt, coe_neg_sphere, ← ht₀u, coe_bdPt]
    apply mink3_ext <;> simp [mink3]
  refine ⟨mink3 0 (Real.sin (2 * Real.pi * t₀)) (-Real.cos (2 * Real.pi * t₀)), ?_, fun t => ?_⟩
  · intro h
    obtain ⟨c, hc⟩ := (tpMk_eq_zero_iff xPt).1 h
    rw [hu] at hc
    have h0 := congrArg (fun v : 𝕄 => v.1) hc
    have h1 := congrArg (fun v : 𝕄 => v.2 0) hc
    have h2 := congrArg (fun v : 𝕄 => v.2 1) hc
    simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, mink3_fst, mink3_snd_zero,
      mink3_snd_one, smul_eq_mul] at h0 h1 h2
    have hc0 : c = 0 := by linarith
    rw [hc0] at h1 h2
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * t₀)
    nlinarith
  · rw [arcVec, hu, Real.cos_pi_sub, Real.sin_pi_sub]
    have e : Real.pi * (t₀ + t) = 2 * Real.pi * t₀ - Real.pi * (t₀ - t) := by ring
    apply mink3_ext <;>
      simp only [pairVec, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        PiLp.add_apply, PiLp.smul_apply, mink3_fst, mink3_snd_zero, mink3_snd_one, smul_eq_mul, e,
        Real.cos_sub, Real.sin_sub]
    · ring
    · ring
    · ring

/-- **The points of `dS²` with fixed label `u₀` have one direction at `x = −u₀`.** -/
theorem exists_dir : ∃ v : Link xPt, ∀ ρ : HS.piece 2 .deSitter,
    dsLabel (-1) neg_one_sq ρ = baseU → dirOf xPt ((ρ : HS 2) : 𝕄) = v := by
  obtain ⟨t₀, ht₀, ht₀u⟩ := PosposLeaf.exists_window hsTorusX_baseU
  obtain ⟨w₀, hw₀, hv⟩ := exists_apexDir ht₀u
  refine ⟨dirOf xPt w₀, fun ρ hρ => ?_⟩
  have hne : dsLabel 1 (one_pow 2) ρ ≠ baseU := by
    rw [← hρ]; exact dsLabel_ne (one_pow 2) ρ
  obtain ⟨t, ht, htu⟩ := exists_bdPt_eq (a := t₀ - 1) (w := dsLabel 1 (one_pow 2) ρ) (by
    rw [bdPt_eq_bdPt_iff.2 ⟨-1, by push_cast; ring⟩, ht₀u]; exact hne)
  have ht' : t ∈ Ioo (t₀ - 1) t₀ := ⟨ht.1, by linarith [ht.2]⟩
  have e1 : (ρ : HS 2) = rayNormalize (HS.pole 2) (pairVec t₀ t) := by
    rw [← coe_pairPt_eq ht']
    exact congrArg Subtype.val (eq_pairPt (bdPt_ne_of_mem ht') htu.symm (hρ.trans ht₀u.symm))
  have h0 : pairVec t₀ t ≠ 0 := pairVec_ne_zero t₀ t
  have e2 : (ρ : HS 2) = arcPt xPt w₀ (Real.pi - Real.pi * (t₀ - t)) := by
    rw [e1, arcPt, ← hv t]
    exact Subtype.ext (by rw [coe_rayNormalize _ h0, coe_rayNormalize _ h0])
  rw [e2]
  exact dirOf_arcPt xPt hw₀ (by nlinarith [ht'.1, Real.pi_pos])
    (by nlinarith [ht'.2, Real.pi_pos])

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **Along one segment, the cut-open chart read backwards runs to an end of the suspension**: points
`ρ` of the target of `χ` with one direction `v` at `p`, converging to `y ∈ HS²`; if `y` is met by
the arcs from `p` at height `τ₀` only, then `χ⁻¹ ρ → [σ₀, τ₀]`. -/
theorem tendsto_symm_of_dir {u₀ : HS.piece 2 .bdPlus} (D : CutChart C u₀) {α : Type*}
    {f : Filter α} [f.NeBot] {ρ : α → HS 2} {v : Link C.pt} (ht : ∀ᶠ a in f, ρ a ∈ D.χ.target)
    (hd : ∀ᶠ a in f, dirOf C.pt ((ρ a : HS 2) : 𝕄) = v) {y : HS 2} (hy : Tendsto ρ f (𝓝 y))
    {τ₀ : Icc (0 : ℝ) Real.pi}
    (huniq : ∀ (w : 𝕄) (τ : Icc (0 : ℝ) Real.pi), tpMk C.pt w ≠ 0 → arcPt C.pt w τ = y → τ = τ₀) :
    Tendsto (fun a => D.χ.symm (ρ a)) f (𝓝 (BiSusp.mk (D.c.symm v) τ₀)) := by
  set σ₀ := D.c.symm v
  set W := D.Δ.canLift D.c σ₀
  set T : α → Icc (0 : ℝ) Real.pi := fun a =>
    projIcc 0 Real.pi Real.pi_pos.le (arcAngle C.pt (ρ a) W) with hT
  have e1 : ∀ᶠ a in f, D.χ.symm (ρ a) = BiSusp.mk σ₀ (T a) := by
    filter_upwards [hd] with a ha
    rw [D.Δ.cone_symm_apply D.hc, ha]
  have e2 : ∀ᶠ a in f, arcPt C.pt W (T a) = ρ a := by
    filter_upwards [e1, ht] with a h1 h2
    have h3 : D.χ (D.χ.symm (ρ a)) = ρ a := D.χ.right_inv h2
    rw [h1] at h3
    exact h3
  have hW : tpMk C.pt W ≠ 0 := by
    obtain ⟨a, h1, h2⟩ := (ht.and hd).exists
    have hv : v ∈ D.c.target := by rw [← h2]; exact h1.2
    exact (D.Δ.isConeLift_canLift D.hc).tpMk_ne σ₀ (D.c.map_target hv)
  have hTT : Tendsto T f (𝓝 τ₀) := by
    refine tendsto_nhds_of_unique_mapClusterPt fun τ hτ => huniq W τ hW ?_
    set φ : Icc (0 : ℝ) Real.pi → HS 2 := fun τ => arcPt C.pt W τ with hφ
    have hca : ContinuousAt φ τ :=
      (continuousAt_arcPt C.pt hW (τ : ℝ)).comp (f := fun τ : Icc (0 : ℝ) Real.pi => (W, (τ : ℝ)))
        (continuous_const.prodMk continuous_subtype_val).continuousAt
    have h1 : MapClusterPt (φ τ) f (φ ∘ T) := MapClusterPt.continuousAt_comp hca hτ
    have h2 : Tendsto (φ ∘ T) f (𝓝 y) :=
      hy.congr' (e2.mono fun a ha => ha.symm)
    have h3 : ClusterPt (φ τ) (𝓝 y) := ClusterPt.mono h1 h2
    haveI : (𝓝 (φ τ) ⊓ 𝓝 y).NeBot := h3
    exact eq_of_nhds_neBot this
  have h4 : Tendsto (fun a => BiSusp.mk σ₀ (T a)) f (𝓝 (BiSusp.mk σ₀ τ₀)) :=
    (BiSusp.continuous_mk'.comp (Continuous.prodMk_right σ₀)).continuousAt.tendsto.comp hTT
  exact h4.congr' (e1.mono fun a ha => ha.symm)

/-- The arcs from `p` reach `−p` at height `π` only. -/
theorem arc_eq_neg {p : HS 2} (w : 𝕄) (τ : Icc (0 : ℝ) Real.pi) (hw : tpMk p w ≠ 0)
    (h : arcPt p w τ = -p) : τ = ⟨Real.pi, Real.pi_pos.le, le_rfl⟩ := by
  refine Subtype.ext (le_antisymm τ.2.2 (not_lt.1 fun hlt => ?_))
  rcases τ.2.1.lt_or_eq with h0 | h0
  · exact ((tpMk_ne_zero_iff p).1 (tpMk_arcPt_ne_zero p hw h0 hlt)).2 h
  · rw [← h0, arcPt_zero] at h
    exact neg_ne_self_hs p h.symm

/-- The arcs from `p` reach `p` at height `0` only. -/
theorem arc_eq_self {p : HS 2} (w : 𝕄) (τ : Icc (0 : ℝ) Real.pi) (hw : tpMk p w ≠ 0)
    (h : arcPt p w τ = p) : τ = ⟨0, le_rfl, Real.pi_pos.le⟩ := by
  refine Subtype.ext (le_antisymm (not_lt.1 fun hlt => ?_) τ.2.1)
  rcases τ.2.2.lt_or_eq with h0 | h0
  · exact ((tpMk_ne_zero_iff p).1 (tpMk_arcPt_ne_zero p hw hlt h0)).1 h
  · rw [h0, arcPt_pi] at h
    exact neg_ne_self_hs p h

variable {ζ : ℝ}

/-- **From the torus into the suspension**: if `χ⁻¹ ρ → z ∈ N` along points `ρ` of the band about
the cut leaf, off its closure, then their classes in the completed surface converge to `ι₂ z`. -/
theorem tendsto_completed {u₀ : HS.piece 2 .bdPlus} (D : CutChart C u₀) (hζ : 0 < ζ)
    (hu₀ : 0 < hsTorusX (u₀ : HS 2)) {α : Type*} {f : Filter α} {ρ : α → HS 2}
    {g : α → D.Space hζ hu₀} (n : D.N hζ hu₀) (h : Tendsto (fun a => D.χ.symm (ρ a)) f (𝓝 (n : BiSusp L)))
    (hg : ∀ᶠ a in f, ∃ (hb : ρ a ∈ PosposComplete.band ζ u₀)
      (hK : orbitMk (Multiplicative ℤ) (HSTorus.mk ζ (ρ a) hb.1) ∉ K ζ u₀),
      ρ a ∉ closure (leaf u₀) ∧
      g a = Causal.Gluing.ι₁ (D.j₁ hζ hu₀) (D.j₂ hζ hu₀) ⟨_, hK⟩) :
    Tendsto g f (𝓝 (Causal.Gluing.ι₂ (D.j₁ hζ hu₀) (D.j₂ hζ hu₀) n)) := by
  have hca := (D.apexChart hζ hu₀).continuousAt_symm (mem_apexChart_target D hζ hu₀ n.2)
  have h1 := hca.tendsto.comp h
  rw [apexChart_symm_apply D hζ hu₀ n] at h1
  refine h1.congr' ?_
  filter_upwards [hg] with a ⟨hb, hK, hℓ, hga⟩
  have hW := D.symm_mem_W hζ hu₀ hb hℓ
  have ht : ρ a ∈ D.χ.target := by rw [D.target_eq]; exact hℓ
  have hj : D.j₁ hζ hu₀ ⟨D.χ.symm (ρ a), hW⟩ = ⟨_, hK⟩ := by
    apply Subtype.ext
    show orbitMk (Multiplicative ℤ) (D.Q hζ hu₀ ⟨D.χ.symm (ρ a), hW⟩) = _
    exact congrArg _ (HSTorus.ext (D.χ.right_inv ht))
  rw [hga, ← hj, Causal.Gluing.ι₁_j₁]
  exact apexChart_symm_apply D hζ hu₀ ⟨D.χ.symm (ρ a), D.W_le_N hζ hu₀ hW⟩

/-- **The exceptional future ray converges to `ȳ`** in the completed surface, read through any map
`Ψ` which is the identity on `M₁` (the torus minus the closed leaf). -/
theorem tendsto_yBar {cs : ChartedSpace (Link xPt) L}
    {hcs : HasGroupoid L (gxGroupoid (GammaP xPt) (Link xPt))} {hL : IsCircle L}
    (D : CutChart (GammaLinkCircle.mk xPt cs hcs hL) baseU) (hζ : 0 < ζ) {l : ℝ}
    {Ψ : Sp hζ l → D.Space hζ hsTorusX_baseU}
    (hΨ : ∀ m : M₁ hζ hsTorusX_baseU, Ψ (i₁ hζ l m) =
      Causal.Gluing.ι₁ (D.j₁ hζ hsTorusX_baseU) (D.j₂ hζ hsTorusX_baseU) m)
    {t₂ : ℝ} (ht₂ : t₂ ∈ Win) (ht₂u : bdPt t₂ = HS.boost (1 : Fin 2) ζ • baseU) (d : Sp hζ l) :
    Tendsto (Ψ ∘ ray hζ hsTorusX_baseU (parab_smul_baseU l) d t₂) (𝓝[<] t₂)
      (𝓝 (D.yBar hζ hsTorusX_baseU)) := by
  obtain ⟨t₀, ht₀, ht₀u⟩ := PosposLeaf.exists_window hsTorusX_baseU
  have hF₀ : angF t₀ = hsTorusF (baseU : HS 2) := by rw [← (window_bdPt ht₀).2, ht₀u]
  have hF₂ : angF t₂ = hsTorusF (baseU : HS 2) + 2 * ζ := by
    rw [← (window_bdPt ht₂).2, ht₂u, (boost_smul_u₀ (ζ := ζ) hsTorusX_baseU).2]
  have hmono := strictMonoOn_angF
  have h02 : t₀ < t₂ := (hmono.lt_iff_lt ht₀ ht₂).1 (by rw [hF₀, hF₂]; linarith)
  obtain ⟨m, hm, hmF⟩ := intermediate_value_Ioo h02.le
    (continuousOn_angF.mono fun x hx => ⟨by linarith [ht₀.1, hx.1], by linarith [ht₂.2, hx.2]⟩)
    (show hsTorusF (baseU : HS 2) + ζ ∈ Ioo (angF t₀) (angF t₂) from
      ⟨by rw [hF₀]; linarith, by rw [hF₂]; linarith⟩)
  have hmw : m ∈ Win := ⟨by linarith [ht₀.1, hm.1], by linarith [ht₂.2, hm.2]⟩
  set B := HS.boost (1 : Fin 2) ζ with hBdef
  set ρ : ℝ → HS 2 := fun t => B⁻¹ • rayNormalize (HS.pole 2) (pairVec t₂ t) with hρdef
  have hev : ∀ᶠ t in 𝓝[<] t₂, t ∈ Ioo m t₂ := Ioo_mem_nhdsLT hm.2
  -- the points near the end
  have key : ∀ t ∈ Ioo m t₂, ∃ (ht : t ∈ Ioo (t₂ - 1) t₂)
      (h : InBand ζ baseU (pairPt (bdPt t) (bdPt t₂) (bdPt_ne_of_mem ht) : HS 2)),
      ρ t = ((B⁻¹ • pairPt (bdPt t) (bdPt t₂) (bdPt_ne_of_mem ht) : HS.piece 2 .deSitter) : HS 2) ∧
      ∃ hV : ρ t ∈ VMinus ζ baseU,
        orbitMk (Multiplicative ℤ) (HSTorus.mk ζ (ρ t) (strip_subset_omega _ _ hV)) =
          orbitMk (Multiplicative ℤ) (bandPt h : HSTorus ζ) := by
    intro t ht
    have htI : t ∈ Ioo (t₂ - 1) t₂ := ⟨by linarith [ht.1, hmw.1, ht₂.2], ht.2⟩
    have htw : t ∈ Win := ⟨by linarith [ht.1, hmw.1], by linarith [ht.2, ht₂.2]⟩
    set σ := pairPt (bdPt t) (bdPt t₂) (bdPt_ne_of_mem htI) with hσ
    have h : InBand ζ baseU (σ : HS 2) :=
      inBand_pairPt ht₀ ht₀u ht₂ ht₂u (by linarith [hm.1, ht.1]) ht.2 _ _
    have hw := window_pairPt htw _ (bdPt_ne_of_mem htI)
    have he : ρ t = ((B⁻¹ • σ : HS.piece 2 .deSitter) : HS 2) := by
      rw [coe_smul_piece, hσ, coe_pairPt_eq htI]
    have hF : hsTorusF (ρ t) = angF t - 2 * ζ := by
      rw [he, coe_smul_piece, hBdef, boost_inv, hsTorusF_boost _ h.1, hw.2]; ring
    have hX : 0 < hsTorusX (ρ t) := by
      rw [he, coe_smul_piece, hBdef, boost_inv]
      obtain ⟨c, hc, hcX⟩ := hsTorusX_boost (-ζ) (mem_closedDS_of_mem_deSitter σ.2)
      rw [hcX]; exact mul_pos hc hw.1
    have h1 := hmono hmw htw ht.1
    have h2 := hmono htw ht₂ ht.2
    have hV : ρ t ∈ VMinus ζ baseU :=
      ⟨by rw [he]; exact (B⁻¹ • σ).2, hX,
        by show hsTorusF (baseU : HS 2) - ζ < _; rw [hF]; linarith,
        by show _ < hsTorusF (baseU : HS 2); rw [hF]; linarith⟩
    refine ⟨htI, h, he, hV, ?_⟩
    have e : (bandPt h : HSTorus ζ) = (Multiplicative.ofAdd (1 : ℤ)) •
        HSTorus.mk ζ (ρ t) (strip_subset_omega _ _ hV) := by
      apply HSTorus.ext
      rw [HSTorus.val_smul]
      show (σ : HS 2) = HS.boost (1 : Fin 2) ((Multiplicative.ofAdd (1 : ℤ)).toAdd * ζ) • ρ t
      rw [toAdd_ofAdd, Int.cast_one, one_mul, he, coe_smul_piece, hBdef, smul_inv_smul]
    rw [e, orbitMk_smul]
  have hnℓ : ∀ t ∈ Ioo m t₂, ρ t ∉ closure (leaf baseU) := fun t ht h => by
    obtain ⟨-, -, -, hV, -⟩ := key t ht
    exact (hV.2.2.2).ne (hsTorusF_of_mem_closure_leaf h)
  obtain ⟨v, hv⟩ := exists_dir
  have hlim : Tendsto ρ (𝓝[<] t₂) (𝓝 (-(xPt : HS 2))) := by
    have h1 := ((continuous_const_smul B⁻¹).tendsto _).comp (tendsto_pairVec t₂)
    have e : B⁻¹ • ((bdPt t₂ : HS.piece 2 .bdPlus) : HS 2) = -(xPt : HS 2) := by
      rw [ht₂u, coe_smul_piece, inv_smul_smul, xPt, neg_neg]
    rw [e] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hs := tendsto_symm_of_dir D (f := 𝓝[<] t₂) (ρ := ρ) (v := v)
    (hev.mono fun t ht => by rw [D.target_eq]; exact hnℓ t ht)
    (hev.mono fun t ht => by
      obtain ⟨htI, h, he, -⟩ := key t ht
      rw [he]
      refine hv _ ?_
      rw [dsLabel_smul, dsLabel_neg_pairPt, ht₂u, inv_smul_smul])
    hlim arc_eq_neg
  haveI := (GammaLinkCircle.mk xPt cs hcs hL).nonempty
  refine tendsto_completed D hζ hsTorusX_baseU ⟨BiSusp.south L, D.south_mem_N hζ hsTorusX_baseU⟩
    (ρ := ρ) ?_ (hev.mono fun t ht => ?_)
  · convert hs using 2
    exact BiSusp.mk_eq_mk.2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · obtain ⟨htI, h, he, hV, ho⟩ := key t ht
    refine ⟨⟨strip_subset_omega _ _ hV, hV.2.2.1, by linarith [hV.2.2.2]⟩, ?_, hnℓ t ht, ?_⟩
    · rw [ho]; exact orbitMk_notMem_K_of_band hζ (bandPt h).2
    · show Ψ (ray hζ hsTorusX_baseU (parab_smul_baseU l) d t₂ t) = _
      rw [ray_eq hζ hsTorusX_baseU (parab_smul_baseU l) d htI h]
      refine (hΨ _).trans (congrArg _ (Subtype.ext ho.symm))

/-- **The exceptional past ray comes from `x̄`** in the completed surface, read through any map `Ψ`
which is the identity on `M₁`. -/
theorem tendsto_xBar {cs : ChartedSpace (Link xPt) L}
    {hcs : HasGroupoid L (gxGroupoid (GammaP xPt) (Link xPt))} {hL : IsCircle L}
    (D : CutChart (GammaLinkCircle.mk xPt cs hcs hL) baseU) (hζ : 0 < ζ) {l : ℝ}
    {Ψ : Sp hζ l → D.Space hζ hsTorusX_baseU}
    (hΨ : ∀ m : M₁ hζ hsTorusX_baseU, Ψ (i₁ hζ l m) =
      Causal.Gluing.ι₁ (D.j₁ hζ hsTorusX_baseU) (D.j₂ hζ hsTorusX_baseU) m)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Win) (ht₀u : bdPt t₀ = baseU) (d : Sp hζ l) :
    Tendsto (Ψ ∘ ray hζ hsTorusX_baseU (parab_smul_baseU l) d (t₀ + 1)) (𝓝[>] t₀)
      (𝓝 (D.xBar hζ hsTorusX_baseU)) := by
  obtain ⟨hX2, hF2⟩ := boost_smul_u₀ (ζ := ζ) hsTorusX_baseU
  obtain ⟨t₂, ht₂, ht₂u⟩ := PosposLeaf.exists_window hX2
  have hF₀ : angF t₀ = hsTorusF (baseU : HS 2) := by rw [← (window_bdPt ht₀).2, ht₀u]
  have hF₂ : angF t₂ = hsTorusF (baseU : HS 2) + 2 * ζ := by
    rw [← (window_bdPt ht₂).2, ht₂u, hF2]
  have hmono := strictMonoOn_angF
  have h02 : t₀ < t₂ := (hmono.lt_iff_lt ht₀ ht₂).1 (by rw [hF₀, hF₂]; linarith)
  obtain ⟨m, hm, hmF⟩ := intermediate_value_Ioo h02.le
    (continuousOn_angF.mono fun x hx => ⟨by linarith [ht₀.1, hx.1], by linarith [ht₂.2, hx.2]⟩)
    (show hsTorusF (baseU : HS 2) + ζ ∈ Ioo (angF t₀) (angF t₂) from
      ⟨by rw [hF₀]; linarith, by rw [hF₂]; linarith⟩)
  have hmw : m ∈ Win := ⟨by linarith [ht₀.1, hm.1], by linarith [ht₂.2, hm.2]⟩
  have hu1 : bdPt (t₀ + 1) = baseU := by
    rw [← ht₀u]; exact bdPt_eq_bdPt_iff.2 ⟨1, by push_cast; ring⟩
  set ρ : ℝ → HS 2 := fun t => rayNormalize (HS.pole 2) (pairVec (t₀ + 1) t) with hρdef
  have hev : ∀ᶠ t in 𝓝[>] t₀, t ∈ Ioo t₀ m := Ioo_mem_nhdsGT hm.1
  have key : ∀ t ∈ Ioo t₀ m, ∃ (ht : t ∈ Ioo (t₀ + 1 - 1) (t₀ + 1))
      (_ : InBand ζ baseU (pairPt (bdPt t) (bdPt (t₀ + 1)) (bdPt_ne_of_mem ht) : HS 2)),
      ρ t = (pairPt (bdPt t) (bdPt (t₀ + 1)) (bdPt_ne_of_mem ht) : HS 2) ∧
      hsTorusF (ρ t) = angF t := by
    intro t ht
    have htI : t ∈ Ioo (t₀ + 1 - 1) (t₀ + 1) :=
      ⟨by linarith [ht.1], by linarith [ht.2, hmw.2, ht₀.1]⟩
    have htw : t ∈ Win := ⟨by linarith [ht.1, ht₀.1], by linarith [ht.2, hmw.2]⟩
    have he : ρ t = (pairPt (bdPt t) (bdPt (t₀ + 1)) (bdPt_ne_of_mem htI) : HS 2) :=
      (coe_pairPt_eq htI).symm
    exact ⟨htI, inBand_pairPt ht₀ ht₀u ht₂ ht₂u ht.1 (by linarith [ht.2, hm.2]) _ _, he,
      by rw [he]; exact (window_pairPt htw _ (bdPt_ne_of_mem htI)).2⟩
  have hFt : ∀ t ∈ Ioo t₀ m, hsTorusF (baseU : HS 2) < hsTorusF (ρ t) ∧
      hsTorusF (ρ t) < hsTorusF (baseU : HS 2) + ζ := fun t ht => by
    obtain ⟨-, -, -, hF⟩ := key t ht
    have htw : t ∈ Win := ⟨by linarith [ht.1, ht₀.1], by linarith [ht.2, hmw.2]⟩
    rw [hF, ← hF₀, hF₀, ← hmF]
    exact ⟨by rw [← hF₀]; exact hmono ht₀ htw ht.1, hmono htw hmw ht.2⟩
  have hnℓ : ∀ t ∈ Ioo t₀ m, ρ t ∉ closure (leaf baseU) := fun t ht h =>
    (hFt t ht).1.ne' (hsTorusF_of_mem_closure_leaf h)
  obtain ⟨v, hv⟩ := exists_dir
  have hlim : Tendsto ρ (𝓝[>] t₀) (𝓝 (xPt : HS 2)) := by
    have h1 := tendsto_pairVec_sub_one (t₀ + 1)
    rw [hu1, add_sub_cancel_right] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hs := tendsto_symm_of_dir D (f := 𝓝[>] t₀) (ρ := ρ) (v := v)
    (hev.mono fun t ht => by rw [D.target_eq]; exact hnℓ t ht)
    (hev.mono fun t ht => by
      obtain ⟨htI, h, he, -⟩ := key t ht
      rw [he]
      exact hv _ (by rw [dsLabel_neg_pairPt, hu1]))
    hlim arc_eq_self
  haveI := (GammaLinkCircle.mk xPt cs hcs hL).nonempty
  refine tendsto_completed D hζ hsTorusX_baseU ⟨BiSusp.north L, D.north_mem_N hζ hsTorusX_baseU⟩
    (ρ := ρ) ?_ (hev.mono fun t ht => ?_)
  · convert hs using 2
    exact BiSusp.mk_eq_mk.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · obtain ⟨htI, h, he, -⟩ := key t ht
    have hb : InBand ζ baseU (ρ t) := by rw [he]; exact h
    refine ⟨⟨hb.1, by linarith [(hFt t ht).1], (hFt t ht).2⟩,
      orbitMk_notMem_K_of_band hζ (bandPt hb).2, hnℓ t ht, ?_⟩
    show Ψ (ray hζ hsTorusX_baseU (parab_smul_baseU l) d (t₀ + 1) t) = _
    rw [ray_eq hζ hsTorusX_baseU (parab_smul_baseU l) d htI h,
      bandMap_congr hζ hsTorusX_baseU (parab_smul_baseU l) h hb he.symm]
    exact hΨ _

end Apex

/-! ## 6. The two ends exclude each other -/

/-- **Two increasing rays from one point with different kinds of limits** (abstract form). `R` is
transitive and total above `x`; the intervals of `R` starting in `D` lie in compact subsets of `D`;
an interval with ends on a connected `K ⊆ D` lies in `K`. Then no two rays `c`, `e` from `x`,
increasing for `R`, have `c → q ∉ D` and `Ψ ∘ e → y ∉ range Ψ`, `e` continuous in `D`. -/
theorem rays_exclusive {M Y : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace Y]
    [T2Space Y] {R : M → M → Prop} {D : Set M} (htr : ∀ {u v w}, R u v → R v w → R u w) {x : M}
    (hx : x ∈ D) (htot : ∀ u v, R x u → R x v → R u v ∨ R v u)
    (hI : ∀ u ∈ D, ∀ v, R u v → ∃ K, IsCompact K ∧ K ⊆ D ∧ ∀ w, R u w → R w v → w ∈ K)
    (hC : ∀ K, IsPreconnected K → K ⊆ D → ∀ u ∈ K, ∀ v ∈ K, (∀ k ∈ K, R u k) →
      ∀ w, R u w → R w v → w ∈ K)
    {c : ℝ → M} {a b : ℝ} (hab : a < b) (hcx : ∀ t ∈ Ico a b, R x (c t))
    (hcm : ∀ t ∈ Ico a b, ∀ t' ∈ Ico a b, t ≤ t' → R (c t) (c t')) {q : M}
    (hcq : Tendsto c (𝓝[<] b) (𝓝 q)) (hq : q ∉ D)
    {e : ℝ → M} {a' b' : ℝ} (hab' : a' < b') (hex : ∀ t ∈ Ico a' b', R x (e t))
    (hem : ∀ t ∈ Ico a' b', ∀ t' ∈ Ico a' b', t ≤ t' → R (e t) (e t'))
    (hec : ContinuousOn e (Ico a' b')) (heD : ∀ t ∈ Ico a' b', e t ∈ D)
    {Ψ : M → Y} (hΨ : Continuous Ψ) {y : Y} (hey : Tendsto (Ψ ∘ e) (𝓝[<] b') (𝓝 y))
    (hy : ∀ m, Ψ m ≠ y) : False := by
  have hcU : ∀ z, R x z → ∃ t ∈ Ico a b, R z (c t) := by
    intro z hz
    by_contra hno
    push Not at hno
    obtain ⟨K, hK, hKD, hKI⟩ := hI x hx z hz
    have hev : ∀ᶠ t in 𝓝[<] b, c t ∈ K := by
      filter_upwards [Ioo_mem_nhdsLT hab] with t ht
      have ht' := Ioo_subset_Ico_self ht
      exact hKI _ (hcx t ht') ((htot _ _ (hcx t ht') hz).resolve_right (hno t ht'))
    exact hq (hKD (hK.isClosed.mem_of_tendsto hcq hev))
  have heU : ∀ z, R x z → ∃ t ∈ Ico a' b', R z (e t) := by
    intro z hz
    by_contra hno
    push Not at hno
    obtain ⟨K, hK, hKD, hKI⟩ := hI x hx z hz
    have hev : ∀ᶠ t in 𝓝[<] b', (Ψ ∘ e) t ∈ Ψ '' K := by
      filter_upwards [Ioo_mem_nhdsLT hab'] with t ht
      have ht' := Ioo_subset_Ico_self ht
      exact ⟨_, hKI _ (hex t ht') ((htot _ _ (hex t ht') hz).resolve_right (hno t ht')), rfl⟩
    obtain ⟨m, -, hm⟩ := (hK.image hΨ).isClosed.mem_of_tendsto hey hev
    exact hy m hm
  obtain ⟨U, V, hU, hV, hqU, hyV, hd⟩ := t2_separation (hy q)
  obtain ⟨T, hT, hTU⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hab).1
    (((hΨ.tendsto q).comp hcq) (hU.mem_nhds hqU))
  obtain ⟨S, hS, hSV⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hab').1
    (hey (hV.mem_nhds hyV))
  obtain ⟨T', hT1, hT2⟩ := exists_between hT.2
  obtain ⟨S', hS1, hS2⟩ := exists_between hS.2
  have hS' : S' ∈ Ico a' b' := ⟨by linarith [hS.1], hS2⟩
  obtain ⟨t, ht, hrt⟩ := hcU _ (hex S' hS')
  have ht₁ : max t T' ∈ Ico a b := ⟨le_trans ht.1 (le_max_left _ _), max_lt ht.2 hT2⟩
  have h1 : R (e S') (c (max t T')) := htr hrt (hcm t ht _ ht₁ (le_max_left _ _))
  have hcV : Ψ (c (max t T')) ∈ U := hTU ⟨lt_of_lt_of_le hT1 (le_max_right _ _), ht₁.2⟩
  obtain ⟨s, hs, hrs⟩ := heU _ (hcx _ ht₁)
  have hs₁ : max s S' ∈ Ico a' b' := ⟨le_trans hs.1 (le_max_left _ _), max_lt hs.2 hS2⟩
  have h2 : R (c (max t T')) (e (max s S')) := htr hrs (hem s hs _ hs₁ (le_max_left _ _))
  have hsub : Icc S' (max s S') ⊆ Ico a' b' := fun r hr => ⟨le_trans hS'.1 hr.1, lt_of_le_of_lt hr.2 hs₁.2⟩
  obtain ⟨r, hr, he⟩ := hC (e '' Icc S' (max s S'))
    (isPreconnected_Icc.image e (hec.mono hsub)) (by rintro _ ⟨r, hr, rfl⟩; exact heD r (hsub hr))
    _ ⟨S', ⟨le_rfl, le_max_right _ _⟩, rfl⟩ _ ⟨max s S', ⟨le_max_right _ _, le_rfl⟩, rfl⟩
    (by rintro _ ⟨r, hr, rfl⟩; exact hem _ hS' _ (hsub hr) hr.1) _ h1 h2
  have hrV : Ψ (e r) ∈ V := hSV ⟨lt_of_lt_of_le hS1 hr.1, (hsub hr).2⟩
  rw [he] at hrV
  exact Set.disjoint_left.1 hd hcV hrV

section Exclusive

variable (hζ : 0 < ζ) {l : ℝ}

theorem continuousAt_labTime {f : ℝ → ℝ} (hf : Continuous f) {σ : HS 2}
    (hσ : σ ∈ HS.piece 2 .deSitter) (hX : 0 < hsTorusX σ) : ContinuousAt (labTime f) σ := by
  have h1 := continuousAt_uL hσ hX
  exact (hf.continuousAt.comp h1).sub (hf.continuousAt.comp (h1.add continuous_dL.continuousAt))

/-- The time function `ψ` of the region is continuous on it. -/
theorem continuousAt_psi {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφ : ∀ t, φ (bL ζ t) = φ (pL l t) + 1) {p : Sp hζ l} (hp : p ∈ region hζ l) :
    ContinuousAt (psi hζ l hφ) p := by
  rcases hp with ⟨v, rfl⟩ | ⟨m, ⟨x, hx, hxm⟩, rfl⟩
  · rw [← (isOpenEmbedding_i₂ hζ l).continuousAt_iff]
    have hv := V_sub l v
    exact (continuousAt_labTime (hφc.comp (bL_spec ζ).1.continuous) hv.1 hv.2).comp
      continuous_subtype_val.continuousAt
  · obtain ⟨χ, hz, hχ, -⟩ := exists_isIso_bandMap hζ hsTorusX_baseU (parab_smul_baseU l) ⟨x, hx.1⟩
    have e : i₁ hζ l m = χ ⟨x, hx.1⟩ := by
      rw [hχ]; exact congrArg _ (Subtype.ext hxm.symm)
    rw [e, χ.continuousAt_iff_continuousAt_comp_right (χ.map_source hz), χ.left_inv hz]
    have e2 : psi hζ l hφ ∘ χ = fun y : band ζ baseU => labTime φ (y : HSTorus ζ).val := by
      funext y
      rw [hχ]
      exact g₁_eq hζ _ y.2 rfl
    rw [e2]
    exact ContinuousAt.comp (g := labTime φ) (f := fun y : band ζ baseU => (y : HSTorus ζ).val)
      (x := ⟨x, hx.1⟩) (continuousAt_labTime hφc hx.2.1 hx.2.2)
      (HSTorus.continuous_val.comp continuous_subtype_val).continuousAt

/-- **One future arc with an end in the region**: it lies in the region, its image is compact and
connected, and `ψ` increases strictly between its ends (`φ` as in `exists_conj`). -/
theorem arc_spec {φ : ℝ → ℝ} (hφm : StrictMono φ) (hφ : ∀ t, φ (bL ζ t) = φ (pL l t) + 1)
    {x y : Sp hζ l} (h : (Surf hζ l).IsoFutArc 1 x y) (hxy : x ∈ region hζ l ∨ y ∈ region hζ l) :
    (∃ K, IsCompact K ∧ IsPreconnected K ∧ K ⊆ region hζ l ∧ x ∈ K ∧ y ∈ K ∧
      ∀ k ∈ K, (Surf hζ l).IsoFutArc 1 x k ∧ (Surf hζ l).IsoFutArc 1 k y) ∧
    psi hζ l hφ x ≤ psi hζ l hφ y ∧ (psi hζ l hφ x = psi hζ l hφ y → x = y) := by
  obtain ⟨e, he, hd, c, a, b, hab, hc, rfl, rfl, hl, hle⟩ := h
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hdS : ∀ t ∈ Icc a b, e (c t) ∈ HS.piece 2 .deSitter := fun t ht =>
    isoLeaf_subset_deSitter (one_pow 2) hd (hl t ht).2
  have hK : IsPreconnected (c '' Icc a b) := isPreconnected_Icc.image c hc
  have hKD : c '' Icc a b ⊆ region hζ l := by
    refine hK.subset_left_of_subset_union (isOpen_region hζ l) (isOpen_regionMinus hζ l)
      (disjoint_region hζ l) ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact cover_region hζ l he (hl t ht).1 (hdS t ht)
    · rcases hxy with h | h
      · exact ⟨_, ⟨a, ha, rfl⟩, h⟩
      · exact ⟨_, ⟨b, hb, rfl⟩, h⟩
  refine ⟨⟨_, isCompact_Icc.image_of_continuousOn hc, hK, hKD, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    have h1 : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have h2 : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.1
    refine ⟨⟨e, he, hd, c, a, t, ht.1, hc.mono h1, rfl, rfl, fun s hs => hl s (h1 hs),
      fun s hs s' hs' => hle s (h1 hs) s' (h1 hs')⟩, ⟨e, he, hdS t ht, c, t, b, ht.2, hc.mono h2,
      rfl, rfl, fun s hs => ⟨(hl s (h2 hs)).1, ?_⟩, fun s hs s' hs' => hle s (h2 hs) s' (h2 hs')⟩⟩
    rw [isoLeaf_eq_of_mem (one_pow 2) hd (hl t ht).2]
    exact (hl s (h2 hs)).2
  · refine rel_of_local_Icc
      (R := fun p q => psi hζ l hφ p ≤ psi hζ l hφ q ∧ (psi hζ l hφ p = psi hζ l hφ q → p = q))
      (fun {p q r} h1 h2 => ⟨h1.1.trans h2.1, fun h => ?_⟩) hab fun t ht => ?_
    · have e1 : psi hζ l hφ p = psi hζ l hφ q := le_antisymm h1.1 (h ▸ h2.1)
      exact (h1.2 e1).trans (h2.2 (e1.symm.trans h))
    · obtain ⟨e', he', hte', N, hN, hNm⟩ := psi_local hζ l hφm hφ (hKD ⟨t, ht, rfl⟩)
      obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid
        ((Surf hζ l).compatible e he e' he') (hl t ht).1 hte'
      have hev : ∀ᶠ u in 𝓝[Icc a b] t, c u ∈ N ∧ c u ∈ e'.source ∧ e' (c u) = g • e (c u) :=
        (hc t ht).eventually
          (Filter.Eventually.and hN (Filter.Eventually.and (e'.open_source.mem_nhds hte') hg))
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
      refine ⟨δ, hδ, fun u hu v hv hut hvt huv => ?_⟩
      obtain ⟨u1, u2, u3⟩ := hball ⟨by rwa [Metric.mem_ball, Real.dist_eq], hu⟩
      obtain ⟨v1, v2, v3⟩ := hball ⟨by rwa [Metric.mem_ball, Real.dist_eq], hv⟩
      refine hNm _ u1 _ v1 u2 v2 ?_
      rw [u3, v3, dsLe_smul_iff]
      exact hle u hu v hv huv

/-- **The chains of future arcs with an end in the region**, as `arc_spec`. -/
theorem rel_spec {φ : ℝ → ℝ} (hφm : StrictMono φ) (hφ : ∀ t, φ (bL ζ t) = φ (pL l t) + 1)
    {x y : Sp hζ l} (h : (Surf hζ l).IsoFutLeafRel 1 x y)
    (hxy : x ∈ region hζ l ∨ y ∈ region hζ l) :
    (∃ K, IsCompact K ∧ IsPreconnected K ∧ K ⊆ region hζ l ∧ x ∈ K ∧ y ∈ K ∧
      ∀ k ∈ K, (Surf hζ l).IsoFutLeafRel 1 x k ∧ (Surf hζ l).IsoFutLeafRel 1 k y) ∧
    psi hζ l hφ x ≤ psi hζ l hφ y ∧ (psi hζ l hφ x = psi hζ l hφ y → x = y) := by
  have hreg : ∀ {u v}, (Surf hζ l).IsoFutArc 1 u v → (u ∈ region hζ l ↔ v ∈ region hζ l) := by
    intro u v huv
    constructor
    · intro hu
      obtain ⟨⟨K, -, -, hK, -, hv, -⟩, -⟩ := arc_spec hζ hφm hφ huv (Or.inl hu)
      exact hK hv
    · intro hv
      obtain ⟨⟨K, -, -, hK, hu, -⟩, -⟩ := arc_spec hζ hφm hφ huv (Or.inr hv)
      exact hK hu
  have hregT : ∀ {u v}, (Surf hζ l).IsoFutLeafRel 1 u v →
      (u ∈ region hζ l ↔ v ∈ region hζ l) := by
    intro u v huv
    induction huv with
    | single h => exact hreg h
    | tail _ h ih => exact ih.trans (hreg h)
  have hx : x ∈ region hζ l := hxy.elim id (hregT h).2
  clear hxy
  induction h with
  | single h =>
    obtain ⟨⟨K, h1, h2, h3, h4, h5, h6⟩, h7⟩ := arc_spec hζ hφm hφ h (Or.inl hx)
    exact ⟨⟨K, h1, h2, h3, h4, h5, fun k hk => ⟨.single (h6 k hk).1, .single (h6 k hk).2⟩⟩, h7⟩
  | @tail u v huv h ih =>
    obtain ⟨⟨K, h1, h2, h3, h4, h5, h6⟩, h7, h8⟩ := ih
    obtain ⟨⟨K', h1', h2', h3', h4', h5', h6'⟩, h7', h8'⟩ :=
      arc_spec hζ hφm hφ h (Or.inl (h3 h5))
    refine ⟨⟨K ∪ K', h1.union h1', h2.union u h5 h4' h2', union_subset h3 h3', Or.inl h4,
      Or.inr h5', ?_⟩, h7.trans h7', fun he => ?_⟩
    · rintro k (hk | hk)
      · exact ⟨(h6 k hk).1, (h6 k hk).2.tail h⟩
      · exact ⟨huv.tail (h6' k hk).1, .single (h6' k hk).2⟩
    · have e1 : psi hζ l hφ x = psi hζ l hφ u := le_antisymm h7 (he ▸ h7')
      exact (h8 e1).trans (h8' (e1.symm.trans he))

/-- Two points related to one point of the region are comparable (`GX.SingularHSStructure.isoFutLeafRel_total`; the
surgered surface is Hausdorff). -/
theorem rel_total {x y z : Sp hζ l}
    (hy : (Surf hζ l).IsoFutLeafRel 1 x y ∨ (Surf hζ l).IsoFutLeafRel 1 y x)
    (hz : (Surf hζ l).IsoFutLeafRel 1 x z ∨ (Surf hζ l).IsoFutLeafRel 1 z x) :
    (Surf hζ l).IsoFutLeafRel 1 y z ∨ (Surf hζ l).IsoFutLeafRel 1 z y := by
  haveI := PosposGlue.t2Space hζ hsTorusX_baseU (parab_smul_baseU l)
  have key : ∀ {w}, (Surf hζ l).IsoFutLeafRel 1 x w ∨ (Surf hζ l).IsoFutLeafRel 1 w x →
      w ∈ (Surf hζ l).isoFolLeaf 1 x := by
    rintro w (h | h)
    · exact h.isoLeafRel
    · exact SingularHSStructure.isoLeafRel_symm (one_pow 2) h.isoLeafRel
  exact SingularHSStructure.isoFutLeafRel_total (one_pow 2) (key hy) (key hz)

/-- **An interval of the leaf order with ends on a connected `K ⊆ region` lies in `K`.** -/
theorem mem_of_between {φ : ℝ → ℝ} (hφc : Continuous φ) (hφm : StrictMono φ)
    (hφ : ∀ t, φ (bL ζ t) = φ (pL l t) + 1) {K : Set (Sp hζ l)} (hK : IsPreconnected K)
    (hKD : K ⊆ region hζ l) {u v : Sp hζ l} (hu : u ∈ K) (hv : v ∈ K)
    (hc : (∀ k ∈ K, (Surf hζ l).IsoFutLeafRel 1 u k) ∨ ∀ k ∈ K, (Surf hζ l).IsoFutLeafRel 1 k v)
    {w : Sp hζ l} (h1 : (Surf hζ l).IsoFutLeafRel 1 u w) (h2 : (Surf hζ l).IsoFutLeafRel 1 w v) :
    w ∈ K := by
  obtain ⟨-, m1, -⟩ := rel_spec hζ hφm hφ h1 (Or.inl (hKD hu))
  obtain ⟨-, m2, -⟩ := rel_spec hζ hφm hφ h2 (Or.inr (hKD hv))
  obtain ⟨k, hk, hkw⟩ := hK.intermediate_value hu hv
    (fun p hp => (continuousAt_psi hζ hφc hφ (hKD hp)).continuousWithinAt) ⟨m1, m2⟩
  have hcmp : (Surf hζ l).IsoFutLeafRel 1 k w ∨ (Surf hζ l).IsoFutLeafRel 1 w k := by
    rcases hc with hc | hc
    · exact rel_total hζ (Or.inl (hc k hk)) (Or.inl h1)
    · exact rel_total hζ (Or.inr (hc k hk)) (Or.inr h2)
  have : k = w := by
    rcases hcmp with h | h
    · exact (rel_spec hζ hφm hφ h (Or.inl (hKD hk))).2.2 hkw
    · exact ((rel_spec hζ hφm hφ h (Or.inr (hKD hk))).2.2 hkw.symm).symm
  exact this ▸ hk

/-- A point of the region is a regular de Sitter point. -/
theorem region_subset_regDeSitter : region hζ l ⊆ (Surf hζ l).regDeSitter := by
  intro p hp
  obtain ⟨v, hv, h | h⟩ := region_leaf_cover hζ l hp
  · exact (SingularHSStructure.isoLeafRel_regDeSitter (one_pow 2) h.isoLeafRel).2
  · exact (SingularHSStructure.isoLeafRel_regDeSitter (one_pow 2) h.isoLeafRel).1

theorem notMem_region_of_photon {q : Sp hζ l} {k : HSPiece} (hk : k ≠ .deSitter)
    (hq : q ∈ (Surf hζ l).regPiece k) : q ∉ region hζ l := fun h =>
  Set.disjoint_left.1 (SingularHSStructure.disjoint_regPiece hk) hq
    (region_subset_regDeSitter hζ h)

/-- The curve `ray` is continuous where it is over the band. -/
theorem continuousAt_ray {d : Sp hζ l} {β t : ℝ} (ht : t ∈ Ioo (β - 1) β)
    (h : InBand ζ baseU (pairPt (bdPt t) (bdPt β) (bdPt_ne_of_mem ht) : HS 2)) :
    ContinuousAt (ray hζ hsTorusX_baseU (parab_smul_baseU l) d β) t := by
  have hc : Continuous (pairVec β) := by
    unfold pairVec
    exact continuous_mink3 (by fun_prop) (by fun_prop) (by fun_prop)
  rw [coe_pairPt_eq ht] at h
  exact ContinuousAt.comp (g := bandExt hζ hsTorusX_baseU (parab_smul_baseU l) d)
    (f := fun t => rayNormalize (HS.pole 2) (pairVec β t))
    (continuousAt_bandExt hζ hsTorusX_baseU (parab_smul_baseU l) d h)
    (ContinuousAt.comp (g := rayNormalize (HS.pole 2)) (f := pairVec β)
      (continuousAt_rayNormalize _ (pairVec_ne_zero β t)) hc.continuousAt)

theorem mem_region_cutPt {v : HS.piece 2 .bdPlus} (hv : v ≠ baseU) :
    cutPt hζ l v hv ∈ region hζ l := Or.inl ⟨_, rfl⟩

/-- **The two future ends exclude each other**: a point of the region whose future `1`-leaf runs to a
photon has no exceptional future ray. -/
theorem not_futExc_of_photon (hl : l < -Real.tanh (ζ / 4)) {x : Sp hζ l} (hx : x ∈ region hζ l)
    (h : FutPhoton hζ l x) : ¬ FutExc hζ hsTorusX_baseU (parab_smul_baseU l) x := by
  rintro ⟨t₀, t₂, ta, ht₀, ht₀u, ht₂, ht₂u, h0, h2, he⟩
  obtain ⟨q, hq, c, a, b, hc, hcq⟩ := h
  obtain ⟨φ, hφc, hφm, hφ⟩ := exists_conj hζ hl
  have hl0 : l ≠ 0 := by
    have : 0 < Real.tanh (ζ / 4) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.cosh_pos _)
    intro h; rw [h] at hl; linarith
  obtain ⟨L, _, cs, hcs, hL, -, -, -, -, -, -, -, -, -, -, D, -, -, -, Φ, hsrc, htgt, -, hι₁, -⟩ :=
    PosposIso.pospos_complete_iso hζ hl0
  haveI := D.t2Space hζ hsTorusX_baseU
  haveI := PosposGlue.t2Space hζ hsTorusX_baseU (parab_smul_baseU l)
  have hΦc : Continuous Φ := by
    have := Φ.continuousOn; rw [hsrc] at this; exact continuousOn_univ.1 this
  have hreg : ∀ t ∈ Ico ta t₂, ray hζ hsTorusX_baseU (parab_smul_baseU l) x t₂ t ∈ region hζ l := by
    intro t ht
    obtain ⟨⟨K, -, -, hK, -, hy, -⟩, -⟩ := rel_spec hζ hφm hφ ((he x).rel t ht) (Or.inl hx)
    exact hK hy
  refine rays_exclusive (R := (Surf hζ l).IsoFutLeafRel 1) (D := region hζ l)
    (fun h1 h2 => SingularHSStructure.isoFutLeafRel_trans h1 h2) hx
    (fun u v hu hv => rel_total hζ (Or.inl hu) (Or.inl hv)) (fun u hu v huv => ?_)
    (fun K hK hKD u hu v hv hk w h1 h2 => mem_of_between hζ hφc hφm hφ hK hKD hu hv (Or.inl hk)
      h1 h2) hc.lt hc.rel hc.mono hcq (notMem_region_of_photon hζ (by decide) hq)
    (e := ray hζ hsTorusX_baseU (parab_smul_baseU l) x t₂) (he x).lt (he x).rel (he x).mono
    (fun t ht => ?_) hreg hΦc (tendsto_yBar D hζ hι₁ ht₂ ht₂u x) (fun m hm => ?_)
  · obtain ⟨⟨K, h1, h2, h3, h4, h5, h6⟩, -⟩ := rel_spec hζ hφm hφ huv (Or.inl hu)
    exact ⟨K, h1, h3, fun w hw1 hw2 => mem_of_between hζ hφc hφm hφ h2 h3 h4 h5
      (Or.inl fun k hk => (h6 k hk).1) hw1 hw2⟩
  · have htI : t ∈ Ioo (t₂ - 1) t₂ := ⟨by linarith [ht₀.1, ht₂.2, ht.1], ht.2⟩
    exact (continuousAt_ray hζ htI (inBand_pairPt ht₀ ht₀u ht₂ ht₂u (by linarith [ht.1]) ht.2 _
      _)).continuousWithinAt
  · have := Φ.map_source (x := m) (by rw [hsrc]; trivial)
    rw [htgt, hm] at this
    exact this (Or.inr rfl)

/-- **The two past ends exclude each other**: a point of the region whose past `1`-leaf comes from a
photon has no exceptional past ray. -/
theorem not_pastExc_of_photon (hl : l < -Real.tanh (ζ / 4)) {x : Sp hζ l} (hx : x ∈ region hζ l)
    (h : PastPhoton hζ l x) : ¬ PastExc hζ hsTorusX_baseU (parab_smul_baseU l) x := by
  rintro ⟨t₀, t₂, tb, ht₀, ht₀u, ht₂, ht₂u, h0, h2, he⟩
  obtain ⟨q, hq, c, a, b, hc, hcq⟩ := h
  obtain ⟨φ, hφc, hφm, hφ⟩ := exists_conj hζ hl
  have hl0 : l ≠ 0 := by
    have : 0 < Real.tanh (ζ / 4) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.cosh_pos _)
    intro h; rw [h] at hl; linarith
  obtain ⟨L, _, cs, hcs, hL, -, -, -, -, -, -, -, -, -, -, D, -, -, -, Φ, hsrc, htgt, -, hι₁, -⟩ :=
    PosposIso.pospos_complete_iso hζ hl0
  haveI := D.t2Space hζ hsTorusX_baseU
  haveI := PosposGlue.t2Space hζ hsTorusX_baseU (parab_smul_baseU l)
  have hΦc : Continuous Φ := by
    have := Φ.continuousOn; rw [hsrc] at this; exact continuousOn_univ.1 this
  have hneg : ∀ {a b t : ℝ}, t ∈ Ico (-b) (-a) → -t ∈ Ioc a b := fun ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  set E := ray hζ hsTorusX_baseU (parab_smul_baseU l) x (t₀ + 1) with hE
  have hreg : ∀ t ∈ Ioc t₀ tb, E t ∈ region hζ l := by
    intro t ht
    obtain ⟨⟨K, -, -, hK, hy, -⟩, -⟩ := rel_spec hζ hφm hφ ((he x).rel t ht) (Or.inr hx)
    exact hK hy
  have hEc : ∀ t ∈ Ioc t₀ tb, ContinuousAt E t := fun t ht => by
    have htI : t ∈ Ioo (t₀ + 1 - 1) (t₀ + 1) :=
      ⟨by linarith [ht.1], by linarith [ht₀.1, ht₂.2, ht.2]⟩
    exact continuousAt_ray hζ htI (inBand_pairPt ht₀ ht₀u ht₂ ht₂u ht.1 (by linarith [ht.2]) _ _)
  refine rays_exclusive (R := fun u v => (Surf hζ l).IsoFutLeafRel 1 v u) (D := region hζ l)
    (fun h1 h2 => SingularHSStructure.isoFutLeafRel_trans h2 h1) hx
    (fun u v hu hv => rel_total hζ (Or.inr hv) (Or.inr hu)) (fun u hu v huv => ?_)
    (fun K hK hKD u hu v hv hk w h1 h2 => mem_of_between hζ hφc hφm hφ hK hKD hv hu (Or.inr hk)
      h2 h1) (c := fun t => c (-t)) (neg_lt_neg hc.lt) (fun t ht => hc.rel _ (hneg ht))
    (fun t ht t' ht' hle => hc.mono _ (hneg ht') _ (hneg ht) (neg_le_neg hle))
    (hcq.comp tendsto_neg_nhdsLT_neg) (notMem_region_of_photon hζ (by decide) hq)
    (e := fun t => E (-t)) (neg_lt_neg (he x).lt) (fun t ht => (he x).rel _ (hneg ht))
    (fun t ht t' ht' hle => (he x).mono _ (hneg ht') _ (hneg ht) (neg_le_neg hle))
    (fun t ht => ?_) (fun t ht => hreg _ (hneg ht)) hΦc
    ((tendsto_xBar D hζ hι₁ ht₀ ht₀u x).comp tendsto_neg_nhdsLT_neg) (fun m hm => ?_)
  · obtain ⟨⟨K, h1, h2, h3, h4, h5, h6⟩, -⟩ := rel_spec hζ hφm hφ huv (Or.inr hu)
    exact ⟨K, h1, h3, fun w hw1 hw2 => mem_of_between hζ hφc hφm hφ h2 h3 h4 h5
      (Or.inl fun k hk => (h6 k hk).1) hw2 hw1⟩
  · exact (ContinuousAt.comp (g := E) (f := Neg.neg) (hEc _ (hneg ht))
      continuous_neg.continuousAt).continuousWithinAt
  · have := Φ.map_source (x := m) (by rw [hsrc]; trivial)
    rw [htgt, hm] at this
    exact this (Or.inl rfl)

/-- **On the future side, « photon end » is the negation of « exceptional »** on the region. -/
theorem futPhoton_iff_not_exceptional (hl : l < -Real.tanh (ζ / 4)) {p : Sp hζ l}
    (hp : p ∈ region hζ l) : FutPhoton hζ l p ↔ ¬ FutExceptional hζ l p := by
  refine ⟨?_, fun h => (region_future hζ hl hp).resolve_right fun h' => h h'.1⟩
  rintro ⟨q, hq, h⟩ ⟨w, hw, he, hr | hr⟩
  · exact not_futExc_of_photon hζ hl hp ⟨q, hq, h⟩
      ((cutLeaf_futExc hζ hsTorusX_baseU (parab_smul_baseU l) hw he).of_rel hr)
  · exact not_futExc_of_photon hζ hl (mem_region_cutPt hζ hw) ⟨q, hq, h.of_rel hr⟩
      (cutLeaf_futExc hζ hsTorusX_baseU (parab_smul_baseU l) hw he)

/-- **On the past side, « photon end » is the negation of « exceptional »** on the region. -/
theorem pastPhoton_iff_not_exceptional (hl : l < -Real.tanh (ζ / 4)) {p : Sp hζ l}
    (hp : p ∈ region hζ l) : PastPhoton hζ l p ↔ ¬ PastExceptional hζ l p := by
  refine ⟨?_, fun h => (region_past hζ hl hp).resolve_right fun h' => h h'.1⟩
  rintro ⟨q, hq, h⟩ ⟨w, hw, he, hr | hr⟩
  · exact not_pastExc_of_photon hζ hl hp ⟨q, hq, h⟩
      ((cutLeaf_pastExc hζ hsTorusX_baseU (parab_smul_baseU l) hw he).of_rel hr)
  · exact not_pastExc_of_photon hζ hl (mem_region_cutPt hζ hw) ⟨q, hq, h.of_rel hr⟩
      (cutLeaf_pastExc hζ hsTorusX_baseU (parab_smul_baseU l) hw he)

end Exclusive

/-! ## 7. Assembly -/

section Assembly

variable (hζ : 0 < ζ) {l : ℝ}

/-- **Every leaf of the surgered de Sitter region, both ends** (`λ < −tanh(ζ/4)`, **every**
`p ∈ region hζ λ`; `bbsrem:pospos`, l.2169–2171, on DEC-296's surgered surface). For one and the
same leaf, the one through `p`:
* in the past, it comes from a photon `q` of `regPiece .bdMinus` along an increasing ray to `p`, or
  it passes the point `ℓpt w` of the cut leaf with `B_ζ w = u₀` (before `p` or after it);
* in the future, it runs to a photon `q` of `regPiece .bdPlus` along an increasing ray from `p`, or
  it passes the point `ℓpt w` of the cut leaf with twisted label `P_λ w = B_ζ u₀` (after `p` or
  before it). -/
theorem region_leaf_every (hl : l < -Real.tanh (ζ / 4)) {p : Sp hζ l} (hp : p ∈ region hζ l) :
    ((∃ q ∈ (Surf hζ l).regPiece .bdMinus,
        ComesFrom hζ hsTorusX_baseU (parab_smul_baseU l) p q) ∨
      ∃ w, ∃ hw : w ≠ baseU, HS.boost (1 : Fin 2) ζ • w = baseU ∧
        ((Surf hζ l).IsoFutLeafRel 1 (cutPt hζ l w hw) p ∨
          (Surf hζ l).IsoFutLeafRel 1 p (cutPt hζ l w hw))) ∧
    ((∃ q ∈ (Surf hζ l).regPiece .bdPlus,
        RunsTo hζ hsTorusX_baseU (parab_smul_baseU l) p q) ∨
      ∃ w, ∃ hw : w ≠ baseU, PosposGlue.parab l • w = HS.boost (1 : Fin 2) ζ • baseU ∧
        ((Surf hζ l).IsoFutLeafRel 1 p (cutPt hζ l w hw) ∨
          (Surf hζ l).IsoFutLeafRel 1 (cutPt hζ l w hw) p)) :=
  ⟨(region_past hζ hl hp).imp id And.left, (region_future hζ hl hp).imp id And.left⟩

/-- **A leaf exceptional on neither side joins a photon of `regPiece .bdMinus` to a photon of
`regPiece .bdPlus`**, through `p`: a past ray `c` from `q₋` and a future ray `c′` to `q₊`, every
point of `c` before every point of `c′`. -/
theorem leaf_joins (hl : l < -Real.tanh (ζ / 4)) {p : Sp hζ l} (hp : p ∈ region hζ l)
    (h₁ : ¬ PastExceptional hζ l p) (h₂ : ¬ FutExceptional hζ l p) :
    ∃ q₁ ∈ (Surf hζ l).regPiece .bdMinus, ∃ q₂ ∈ (Surf hζ l).regPiece .bdPlus,
      ∃ (c c' : ℝ → Sp hζ l) (a b a' b' : ℝ),
        PastRay hζ hsTorusX_baseU (parab_smul_baseU l) p c a b ∧ Tendsto c (𝓝[>] a) (𝓝 q₁) ∧
        FutRay hζ hsTorusX_baseU (parab_smul_baseU l) p c' a' b' ∧ Tendsto c' (𝓝[<] b') (𝓝 q₂) ∧
        ∀ t ∈ Ioc a b, ∀ t' ∈ Ico a' b', (Surf hζ l).IsoFutLeafRel 1 (c t) (c' t') := by
  obtain ⟨q₁, hq₁, c, a, b, hc, hT⟩ := (pastPhoton_iff_not_exceptional hζ hl hp).2 h₁
  obtain ⟨q₂, hq₂, c', a', b', hc', hT'⟩ := (futPhoton_iff_not_exceptional hζ hl hp).2 h₂
  exact ⟨q₁, hq₁, q₂, hq₂, c, c', a, b, a', b', hc, hT, hc', hT', fun t ht t' ht' =>
    SingularHSStructure.isoFutLeafRel_trans (hc.rel t ht) (hc'.rel t' ht')⟩

/-- **The exceptional leaves exist on each side**: the leaf through `ℓpt w`,
`w = P_λ⁻¹ B_ζ u₀`, has no photon end in the future; the leaf through `ℓpt w`, `w = B_ζ⁻¹ u₀`, has
none in the past. So the alternatives of `region_leaf_every` cannot be dropped. -/
theorem exists_exceptional (hl : l < -Real.tanh (ζ / 4)) :
    (∃ hw : (PosposGlue.parab l)⁻¹ • HS.boost (1 : Fin 2) ζ • baseU ≠ baseU,
      FutExceptional hζ l (cutPt hζ l _ hw) ∧ ¬ FutPhoton hζ l (cutPt hζ l _ hw)) ∧
    ∃ hw : (HS.boost (1 : Fin 2) ζ)⁻¹ • baseU ≠ baseU,
      PastExceptional hζ l (cutPt hζ l _ hw) ∧ ¬ PastPhoton hζ l (cutPt hζ l _ hw) := by
  have hB : HS.boost (1 : Fin 2) ζ • baseU ≠ baseU := fun h => by
    have := (boost_smul_u₀ (ζ := ζ) hsTorusX_baseU).2
    rw [h] at this
    linarith
  have hw₁ : (PosposGlue.parab l)⁻¹ • HS.boost (1 : Fin 2) ζ • baseU ≠ baseU := fun h =>
    hB ((inv_smul_eq_iff.1 h).trans (Subtype.ext (parab_smul_baseU l)))
  have hw₂ : (HS.boost (1 : Fin 2) ζ)⁻¹ • baseU ≠ baseU := fun h => hB (inv_smul_eq_iff.1 h).symm
  have h₁ : FutExceptional hζ l (cutPt hζ l _ hw₁) := ⟨_, hw₁, smul_inv_smul _ _,
    Or.inl (cutLeaf_rel_refl hζ hsTorusX_baseU (parab_smul_baseU l) hw₁)⟩
  have h₂ : PastExceptional hζ l (cutPt hζ l _ hw₂) := ⟨_, hw₂, smul_inv_smul _ _,
    Or.inl (cutLeaf_rel_refl hζ hsTorusX_baseU (parab_smul_baseU l) hw₂)⟩
  exact ⟨⟨hw₁, h₁, fun h => (futPhoton_iff_not_exceptional hζ hl (mem_region_cutPt hζ hw₁)).1 h h₁⟩,
    ⟨hw₂, h₂, fun h => (pastPhoton_iff_not_exceptional hζ hl (mem_region_cutPt hζ hw₂)).1 h h₂⟩⟩

/-- **Every leaf, read in the completed surface** (`λ < −tanh(ζ/4)`): with a link `L` at
`x = −u₀`, light-like of degree 2 (that its holonomy is `P_λ` is in `pospos_complete_iso`, not
restated), the cut chart `D` and the HS-isomorphism `Φ` of
`GX.PosposIso.pospos_complete_iso` (the identity on the torus minus the closed leaf, onto the
complement of the singular set `{x̄, ȳ}`), the leaf through every `p ∈ region hζ λ` comes from a
photon of `regPiece .bdMinus`, or is exceptional in the past and then a past ray to `p` comes from the
apex `x̄`; and it runs to a photon of `regPiece .bdPlus`, or is exceptional in the future and then a
future ray from `p` runs to the apex `ȳ`. -/
theorem region_leaf_every_completed (hl : l < -Real.tanh (ζ / 4)) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (D : PosposComplete.CutChart C baseU)
      (Φ : OpenPartialHomeomorph (Sp hζ l) (D.Space hζ hsTorusX_baseU)),
      C.pt = PosposLink.xPt ∧ C.HasType (.lightlike false true 2) ∧
      IsSingularHSSurface (D.Space hζ hsTorusX_baseU) (D.completed hζ hsTorusX_baseU) ∧
      (D.completed hζ hsTorusX_baseU).sing =
        {D.xBar hζ hsTorusX_baseU, D.yBar hζ hsTorusX_baseU} ∧
      Φ.source = univ ∧ Φ.target = {D.xBar hζ hsTorusX_baseU, D.yBar hζ hsTorusX_baseU}ᶜ ∧
      (Surf hζ l).IsIso (D.completed hζ hsTorusX_baseU) Φ ∧
      (∀ m : M₁ hζ hsTorusX_baseU, Φ (i₁ hζ l m) =
        Causal.Gluing.ι₁ (D.j₁ hζ hsTorusX_baseU) (D.j₂ hζ hsTorusX_baseU) m) ∧
      ∀ p ∈ region hζ l,
        (PastPhoton hζ l p ∨ (PastExceptional hζ l p ∧ ∃ (c : ℝ → Sp hζ l) (a b : ℝ),
          PastRay hζ hsTorusX_baseU (parab_smul_baseU l) p c a b ∧
          Tendsto (Φ ∘ c) (𝓝[>] a) (𝓝 (D.xBar hζ hsTorusX_baseU)))) ∧
        (FutPhoton hζ l p ∨ (FutExceptional hζ l p ∧ ∃ (c : ℝ → Sp hζ l) (a b : ℝ),
          FutRay hζ hsTorusX_baseU (parab_smul_baseU l) p c a b ∧
          Tendsto (Φ ∘ c) (𝓝[<] b) (𝓝 (D.yBar hζ hsTorusX_baseU)))) := by
  have hl' : l < 0 := by
    have : 0 < Real.tanh (ζ / 4) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.cosh_pos _)
    linarith
  obtain ⟨L, _, cs, hcs, hL, -, -, -, -, -, -, -, -, h1, -, D, -, hs, hsing, Φ, hsrc, htgt, hiso,
    hι₁, -⟩ := PosposIso.pospos_complete_iso hζ hl'.ne
  refine ⟨L, inferInstance, _, D, Φ, rfl, h1.2 hl', hs, hsing, hsrc, htgt, hiso, hι₁,
    fun p hp => ⟨?_, ?_⟩⟩
  · refine (region_past hζ hl hp).imp id fun h => ⟨h.1, ?_⟩
    obtain ⟨t₀, t₂, tb, ht₀, ht₀u, -, -, -, -, he⟩ := h.2
    exact ⟨_, _, _, he p, tendsto_xBar D hζ hι₁ ht₀ ht₀u p⟩
  · refine (region_future hζ hl hp).imp id fun h => ⟨h.1, ?_⟩
    obtain ⟨t₀, t₂, ta, -, -, ht₂, ht₂u, -, -, he⟩ := h.2
    exact ⟨_, _, _, he p, tendsto_yBar D hζ hι₁ ht₂ ht₂u p⟩

end Assembly

/-! ## 8. The instance `ζ = 1`, `λ = −1` -/

section Instance

/-- The photon `[3 : 1]`. -/
def bEnd : HS.piece 2 .bdPlus := rp1ToBdPlus (RP1.mk ⟨3, 1⟩)

/-- `[3 : 1] = B_{log 2} u₀`. -/
theorem bEnd_eq : bEnd = HS.boost (1 : Fin 2) (Real.log 2) • baseU := by
  apply rp1ToBdPlus.symm.injective
  apply smul_left_cancel frameC
  rw [frameC_smul_boost_baseU, bEnd, Homeomorph.symm_apply_apply, frameC_smul_three_one,
    Real.exp_neg, Real.exp_log two_pos]
  norm_num

theorem hsTorusF_bEnd : 1 < hsTorusF (bEnd : HS 2) := by
  rw [bEnd_eq, (boost_baseU _).2]; linarith [Real.log_two_gt_d9]

theorem mHalf_ne_bEnd : mHalf ≠ bEnd := fun h => by
  have h1 := hsTorusF_bEnd
  rw [← h, mHalf, (boost_baseU _).2] at h1
  norm_num at h1

theorem hsTorusX_vLeafEnd : hsTorusX (vLeafEnd : HS 2) = 0 := by
  rw [vLeafEnd, hsTorusX_rp1ToBdPlus, mk_re vLeafEnd_vec_ne]; norm_num

/-- `P_{−1} [1 : −1] = [1 : 1]`. -/
theorem parab_smul_vPast : PosposGlue.parab (-1) • vPast = vLeafEnd := by
  rw [vPast, vLeafEnd, PosposGlue.parab, spinLorentz_smul_bdPlus, slUpper_smul_mk _ one_neg_one_ne]
  congr 1
  rw [Pospos.mk_eq_mk_iff_cross _ vLeafEnd_vec_ne]
  · norm_num
  · intro h
    have := congrArg Complex.im h
    norm_num at this

/-- `B_ζ` fixes `[1 : 1]`. -/
theorem boost_smul_vLeafEnd (a : ℝ) : HS.boost (1 : Fin 2) a • vLeafEnd = vLeafEnd := by
  rw [vLeafEnd, ← spinLorentz_boostSL1, spinLorentz_smul_bdPlus]
  congr 1
  have e : RP1.mk ⟨1, 1⟩ = Pospos.pt 1 := by
    rw [Pospos.pt]
    congr 1
    apply Complex.ext <;> norm_num
  rw [e]
  exact boostSL1_smul_pt_one a

/-- `ℓpt [1 : −1] →⁺ ℓpt [1 : 1]` at `ζ = 1`, `λ = −1`: one return. -/
theorem vPast_rel_vLeafEnd : (Surf one_pos (-1)).IsoFutLeafRel 1
    (cutPt one_pos (-1) vPast vPast_ne) (cutPt one_pos (-1) vLeafEnd vLeafEnd_ne) := by
  have hexit : ((PosposGlue.parab (-1) • vPast : HS.piece 2 .bdPlus) : HS 2) ∉ exitArc 1 baseU := by
    rw [parab_smul_vPast]
    intro h
    have := h.2.1
    rw [hsTorusX_vLeafEnd] at this
    exact lt_irrefl _ this
  have h := leafReturn one_pos hsTorusX_baseU (parab_smul_baseU (-1)) vPast_ne hexit
  rwa [ℓV_congr one_pos hsTorusX_baseU (parab_smul_baseU (-1))
    (show (HS.boost (1 : Fin 2) 1)⁻¹ • PosposGlue.parab (-1) • vPast = vLeafEnd by
      rw [parab_smul_vPast, inv_smul_eq_iff, boost_smul_vLeafEnd]) _ vLeafEnd_ne] at h

/-- **Instance** (`ζ = 1`, `λ = −1 < −tanh(1/4)`), a point off the cut leaf, on a leaf exceptional on
neither side: `p` is the class of the point of `dS²` with moving label `B_{1/2} u₀` and fixed label
`[3 : 1]`. It lies in the region, after the cut-leaf points `ℓpt [1 : −1] →⁺ ℓpt [1 : 1] →⁺ p` of its
leaf; its future `1`-leaf runs to the photon `ι₁ (π [3 : 1])` of `regPiece .bdPlus`, its past `1`-leaf
comes from the photon `ι₁ (π (−B₁ [3 : −1]))` of `regPiece .bdMinus`. -/
theorem leaf_every_one_instance :
    (-1 : ℝ) < -Real.tanh (1 / 4) ∧
    ∃ (h : InBand 1 baseU (pairPt mHalf bEnd mHalf_ne_bEnd : HS 2))
      (h₁ : InBand 1 baseU (-((HS.boost (1 : Fin 2) 1 • rp1ToBdPlus (RP1.mk ⟨3, -1⟩) :
        HS.piece 2 .bdPlus) : HS 2)))
      (h₂ : InBand 1 baseU (bEnd : HS 2)),
      let P := parab_smul_baseU (-1)
      let p : Sp one_pos (-1) := bandMap one_pos hsTorusX_baseU P (bandPt h)
      p ∈ region one_pos (-1) ∧ (∀ v hv, p ≠ cutPt one_pos (-1) v hv) ∧
      (Surf one_pos (-1)).IsoFutLeafRel 1 (cutPt one_pos (-1) vPast vPast_ne)
        (cutPt one_pos (-1) vLeafEnd vLeafEnd_ne) ∧
      (Surf one_pos (-1)).IsoFutLeafRel 1 (cutPt one_pos (-1) vLeafEnd vLeafEnd_ne) p ∧
      bandMap one_pos hsTorusX_baseU P (bandPt h₁) ∈ (Surf one_pos (-1)).regPiece .bdMinus ∧
      ComesFrom one_pos hsTorusX_baseU P p (bandMap one_pos hsTorusX_baseU P (bandPt h₁)) ∧
      bandMap one_pos hsTorusX_baseU P (bandPt h₂) ∈ (Surf one_pos (-1)).regPiece .bdPlus ∧
      RunsTo one_pos hsTorusX_baseU P p (bandMap one_pos hsTorusX_baseU P (bandPt h₂)) ∧
      ¬ PastExceptional one_pos (-1) p ∧ ¬ FutExceptional one_pos (-1) p := by
  have hl : (-1 : ℝ) < -Real.tanh (1 / 4) := leafEnd_one_instance.1
  obtain ⟨hX, hF, h⟩ := mHalf_pairPt bEnd mHalf_ne_bEnd
  have hPv : PosposGlue.parab (-1) • vLeafEnd = bEnd := parab_neg_one_smul_vLeafEnd
  have hex := vLeafEnd_exit
  rw [hPv] at hex
  have hlt : hsTorusF (pairPt mHalf bEnd mHalf_ne_bEnd : HS 2) < hsTorusF (bEnd : HS 2) := by
    rw [hF]; exact hsTorusF_bEnd
  have hp : bandMap one_pos hsTorusX_baseU (parab_smul_baseU (-1)) (bandPt h) ∈
      region one_pos (-1) := by
    rw [region_eq_dsBand]
    exact Or.inr ⟨_, (pairPt _ _ _).2, hX, h, rfl⟩
  have hfut := band_future one_pos hsTorusX_baseU (parab_smul_baseU (-1)) hX h
    (by rw [dsLabel_neg_pairPt]; exact hex.1) (by rw [dsLabel_neg_pairPt]; exact hlt)
  rw [dsLabel_neg_pairPt] at hfut
  obtain ⟨h₂, hreg₂, hr₂⟩ := hfut.resolve_right fun h' => hex.2 h'.1
  have hfrom := band_from_cutLeaf one_pos hsTorusX_baseU (parab_smul_baseU (-1)) hX h
    (fun _ => by rw [dsLabel_neg_pairPt]; exact hlt)
  rw [dsLabel_neg_pairPt] at hfrom
  obtain ⟨hv, hrel⟩ := hfrom
  rw [ℓV_congr one_pos hsTorusX_baseU (parab_smul_baseU (-1))
    (show (PosposGlue.parab (-1))⁻¹ • bEnd = vLeafEnd by rw [← hPv, inv_smul_smul]) _
    vLeafEnd_ne] at hrel
  obtain ⟨-, -, e, -, -, -, h₁, hreg₁, c, a, b, hab, hc, hm, hT⟩ := leafStart_one_instance
  have hr₁ : ComesFrom one_pos hsTorusX_baseU (parab_smul_baseU (-1))
      (cutPt one_pos (-1) vPast vPast_ne)
      (bandMap one_pos hsTorusX_baseU (parab_smul_baseU (-1)) (bandPt h₁)) :=
    ⟨c, a, b, ⟨hab, fun t ht => (hc t ht).1, fun t ht => (hc t ht).2, hm⟩, hT⟩
  have hr₁' := hr₁.of_rel (SingularHSStructure.isoFutLeafRel_trans vPast_rel_vLeafEnd hrel)
  have h₁' : InBand 1 baseU (-((HS.boost (1 : Fin 2) 1 • rp1ToBdPlus (RP1.mk ⟨3, -1⟩) :
      HS.piece 2 .bdPlus) : HS 2)) := by rw [← e]; exact h₁
  rw [bandMap_congr one_pos hsTorusX_baseU (parab_smul_baseU (-1)) h₁ h₁' (by rw [e])] at hreg₁ hr₁'
  refine ⟨hl, h, h₁', h₂, hp, fun v hv he => ?_, vPast_rel_vLeafEnd, hrel, hreg₁, hr₁', hreg₂, hr₂,
    (pastPhoton_iff_not_exceptional one_pos hl hp).1 ⟨_, hreg₁, hr₁'⟩,
    (futPhoton_iff_not_exceptional one_pos hl hp).1 ⟨_, hreg₂, hr₂⟩⟩
  have hr : cutPt one_pos (-1) v hv ∈ range (i₁ one_pos (-1)) := by rw [← he]; exact ⟨_, rfl⟩
  exact ι₂_ℓV_notMem_range_ι₁ one_pos hsTorusX_baseU (parab_smul_baseU (-1)) hv hr

end Instance

end PosposLeafEvery

end GX
