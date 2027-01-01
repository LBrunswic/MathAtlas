import GX.BTZ.CuspCover
import GX.BTZ.CuspFillCauchy

/-!
# A smooth equivariant map `f : ℋ → 𝕄`, constant near each cusp, for an admissible representation; the surface `{κx + f(x)}` and its cusps

Target `T-btz-surj-potential` (`roadmap/roadmap.toml`; plan: `lean-gx/campaign/T-btz-headline-repr/PLAN.md` § 2, step 10).
`papers/btz/legacy/labeled/BTZ_1.tex`, § 4.2. 0 `sorry`, standard axioms, no cited input. **No row is marked**: this is one step of `btzprop:surjective`
(l.1250), certified in `GX/BTZ/Headline.lean`.

> For each $i\in \lsem 1,s\rsem$, define $\Delta_{i}:= \fix(\rho(c_i))$ the line of fixed point of the affine isometry $\rho(c_i)$ in Minkowski space and choose
> some $p_i \in \Delta_i$. (l.1192)

> $\D(t,\alpha) := \rho(\gamma)\left[(\kappa+t)\left\{\alpha_1u_{i_1}+\alpha_2  u_{i_2}+\alpha_3u_{i_3}\right\}
> +\alpha_1 p_{i_1} + \alpha_2p_{i_2}+\alpha_3 p_{i_3}\right]$ […] for $t$ big enough, the affine part becomes negligible (l.1199–1202)

The text interpolates the points `p_i` in ideal triangles. Here they are interpolated by a `ρ_L(Γ)`-invariant partition of unity on `ℋ`, with one function, supported in a
horoball, for each light-like vector of the orbits of the cusps. No triangulation is used, and the surface is smooth, with no crease.

## Results

`ρ` is admissible (`GX.BTZAdm.IsAdmissible`), `s ≥ 1`, `2g − 2 + s > 0`, `uⱼ` is a future light-like vector fixed by `ρ_L(cⱼ)` (`GX.CuspOrbits.IsCuspVec`).

* `exists_fixed_of_tangent`: a parabolic isometry with a tangent translation part has a fixed point (l.1135, l.1192). It is where the tangency is used.
* `exists_potential`: for any `pⱼ` fixed by `ρ(cⱼ)` there are `f : 𝕄 → 𝕄`, `C` and one `t₀ > 0` for all the cusps such that
  1. `f` is `C^∞` at the points of `ℋ`; 2. `f(ρ_L(γ)x) = ρ(γ)f(x)`, `x ∈ ℋ`; 3. `f = pⱼ` near each point of the horoball `{x ∈ ℋ : −⟨x, uⱼ⟩ < t₀}`;
  4. `|df(v)|ₓ ≤ C|v|` for `v` tangent to `ℋ` at `x` (`GX.KappaSurface.TangentBound`);
  5. if `x` and `γx` are in the horoball of `uⱼ`, then `γ ∈ ⟨ρ(cⱼ)⟩`, and the horoballs of two cusps are disjoint modulo `ρ(Γ)`;
  6. `ℋ` is the union of the translates of a compact set and of the smaller horoballs `{−⟨x, uⱼ⟩ < t₀/2}`.
* `exists_cusps`: hence, for `κ = √2C + 1` and `S = {κx + f(x)}`, all that `GX.CuspFillCauchy.exists_fill_cauchyCompact` asks: `ρ(Γ)` acts freely and properly on `S`,
  entire, acausal and null-saturated (`CCAction`); `S` is smooth and space-like; the `s` cusps (`GX.CuspTube.IsCusp`), disjoint modulo `ρ(Γ)`; the compact rest.
* `isCusp_kappa`, `disjoint_cuspPart_kappa`: the passage from `ℋ` to `S_κ` at the cusps, for any `f`.

## The proof

`t` is such that the horoballs `{−⟨x, v⟩ ≤ t}`, `v` in the orbits of the `uⱼ`, cover `ℋ` (`GX.CuspCover.exists_cusp_cover`), `T = max(t, 1)`, `χ(r) = 1` for `r ≤ T` and `0`
for `r ≥ 2T`, smooth (`cut`). `v ↦ p_v` is the equivariant extension of `uⱼ ↦ pⱼ` (`GX.CuspOrbits.exists_cuspPoint`), and
`f(x) = Σ_v χ(−⟨x, v⟩) p_v / Σ_v χ(−⟨x, v⟩)` (`pot`). The sums are finite near each point of `ℋ` (`exists_finset`) and the denominator is positive. The weights are invariant and
have sum `1`, so `f` is equivariant for the affine action. Deep in the horoball of `uⱼ` no other `v` has `−⟨x, v⟩ ≤ 2T` (`GX.CuspOrbits.exists_horoballs`), so `f = pⱼ`. The bands
`t₀/2 ≤ −⟨x, uⱼ⟩ ≤ T` are compact modulo `⟨cⱼ⟩` (`GX.CuspOrbits.exists_compact_period`); this is `K`, where `|df|` is bounded, and `df = 0` in the horoballs.

## Hypothesis checklist

| the title | here |
|---|---|
| `ρ` admissible | ✓ `IsAdmissible ρ`. In `exists_potential` the tangency is replaced by its use, the points `pⱼ`; in `exists_cusps` they are drawn from it |
| `s ≥ 1`, `2g − 2 + s > 0` | ✓ carried (l.1181) |
| « near each cusp » | ✓ on a horoball `{−⟨x, uⱼ⟩ < t₀}`, the same `t₀` for all `j` |
| « constant equal to a fixed point » | ✓ on a neighbourhood in `𝕄` of each point of the horoball, for any choice of the fixed points `pⱼ` and of the `uⱼ` |
| « smooth » | ✓ `ContDiffAt ℝ ∞ f x`, `x ∈ ℋ`, `f` a map on `𝕄`; nothing is said of `f` off a neighbourhood of `ℋ` |

## SCOPE (disclosed)

* (a) `s = 0` (`Γ` cocompact) is not here: there is no `uⱼ`, and the formula is empty.
* (b) `C`, `t₀`, `κ` are not explicit, and depend on the choice of the `pⱼ` and `uⱼ`. `exists_cusps` gives one `S`; that every `κ > √2C` serves is in its proof only.
* (c) The instance, `instance_level_two`, has a linear holonomy; there `f = 0` would do. No instance with a holonomy that is not conjugate to a linear one is given.
* (d) `exists_fixed_of_tangent` gives one point; that the fixed points form a line `pⱼ + ℝuⱼ` (l.1192) is not said.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal as pinned in `lake-manifest.json`.
-/

namespace GX.CuspPotential

open Function hiding graph mem_graph
open Set Filter Topology BTZAdm Causal.Flat CuspOrbits CuspCover KappaSurface
open CuspTube (IsCusp cuspPart mem_cuspPart_iff exists_frame mem_cuspPart_smul_iff btzPaperDev_mem_cuspPart_iff)
open scoped Pointwise ContDiff

/-- `𝕄`. -/
local notation "𝕄" => Causal.Minkowski 2
/-- `⟨x, x⟩`. -/
local notation "𝐐" => Causal.Flat.minkQ
/-- The hyperboloid `{⟨x, x⟩ = −1, t > 0}`. -/
local notation "ℋ" => (graph (hyperboloid 2) : Set (Causal.Minkowski 2))

/-! ## 1. The bound of `df` -/

/-- **One constant for all the cusps**: `|df(v)|ₓ ≤ C|v|` on `ℋ` when `f` is equivariant and `C¹`, and `ℋ` is the union of the translates of a compact `K ⊆ ℋ` and of
a part `U` near each point of which `f` is constant. -/
theorem exists_tangentBound {d : ℕ} {f : Causal.Minkowski d → Causal.Minkowski d} {Γ : Subgroup (isom d)}
    (hd : ∀ x ∈ graph (hyperboloid d), ContDiffAt ℝ 1 f x)
    (he : ∀ γ ∈ Γ, ∀ x ∈ graph (hyperboloid d), f (linOf γ x) = γ • f x)
    {K U : Set (Causal.Minkowski d)} (hK : K ⊆ graph (hyperboloid d)) (hKc : IsCompact K)
    (hU : ∀ x ∈ U, x ∈ graph (hyperboloid d) ∧ ∃ p, f =ᶠ[𝓝 x] fun _ => p)
    (hcov : ∀ x ∈ graph (hyperboloid d), ∃ γ ∈ Γ, ∃ a ∈ K ∪ U, linOf γ a = x) : ∃ C, TangentBound f C := by
  obtain ⟨C, hC, hb⟩ := exists_bound_of_isCompact hK hKc fun x hx => hd x (hK hx)
  refine ⟨C, tangentBound_of_translates hC (fun x hx => (hd x hx).differentiableAt (by simp)) he
    (union_subset hK fun x hx => (hU x hx).1) hcov ?_⟩
  rintro x (hx | hx) v hv
  · exact hb x hx v hv
  · obtain ⟨hxH, p, hp⟩ := hU x hx
    -- `df = 0` where `f` is constant, and `⟨v, v⟩ ≥ 0` for `v` tangent to `ℋ`
    have h0 : fderiv ℝ f x v = 0 := by rw [hp.fderiv_eq]; simp
    have h1 := normQ_nonneg (minkQ_of_mem hxH) v
    rw [normQ, hv] at h1
    rw [h0, normQ]
    simp only [minkQ_zero, minkB_zero_right]
    nlinarith [mul_nonneg (sq_nonneg C) (by linarith : 0 ≤ 𝐐 v)]

/-! ## 2. The cusps of `S_κ`, read on `ℋ` -/

section Kappa

variable {f : 𝕄 → 𝕄} {C κ : ℝ} {Γ : Subgroup (isom 2)} {p u : 𝕄} {c : isom 2} {t : ℝ}

/-- The equation of `ℋ`. -/
theorem mem_hyp_iff {x : 𝕄} : x ∈ ℋ ↔ 𝐐 x = -1 ∧ 0 < x.1 := by
  rw [graph_hyperboloid]; rfl

/-- Each point of the cusp part `{0 < r < κt}` of `p + κℋ` is `κx + f(x)` for an `x` of the horoball `{−⟨x, u⟩ < t}`, if `f = p` there. -/
theorem exists_kappaMap_eq (hκ0 : 0 < κ) (hu : 𝐐 u = 0) (hu0 : 0 < u.1)
    (hp : ∀ x ∈ ℋ, -minkB x u < t → f x = p) {z : 𝕄} (hz : z ∈ cuspPart p u κ (κ * t)) :
    ∃ x ∈ ℋ, -minkB x u < t ∧ kappaMap κ f x = z := by
  obtain ⟨x, h1, h2, h3, rfl⟩ := (mem_cuspPart_iff hu hu0 hκ0).1 hz
  have h4 : -minkB x u < t := lt_of_mul_lt_mul_left h3 hκ0.le
  have h5 := mem_hyp_iff.2 ⟨h2, h1⟩
  exact ⟨x, h5, h4, by rw [kappaMap, hp x h5 h4, add_comm]⟩

/-- **`IsCusp` for `S_κ` is a statement on `ℋ`**: `f = p` on the horoball `{−⟨x|u⟩ < t}`, and the elements of `Γ` that do not take it off itself are the powers
of `c`. That `c` fixes `p` follows. -/
theorem isCusp_kappa (hf : TangentBound f C) (hκ : √2 * C < κ) (hκ0 : 0 < κ)
    (he : ∀ γ ∈ Γ, ∀ x ∈ ℋ, f (linOf γ x) = γ • f x) (hu : 𝐐 u = 0) (hu0 : 0 < u.1) (ht : 0 < t)
    (hp : ∀ x ∈ ℋ, -minkB x u < t → f x = p) (hc : c ∈ Γ) (hcu : linOf c u = u) (hc1 : c ≠ 1)
    (hst : ∀ γ ∈ Γ, ∀ x ∈ ℋ, -minkB x u < t → -minkB (linOf γ x) u < t → γ ∈ Subgroup.zpowers c) :
    IsCusp Γ (kappaSurface κ f) p u κ (κ * t) c where
  null := hu
  fst_pos := hu0
  κ_pos := hκ0
  r₀_pos := mul_pos hκ0 ht
  subset := fun z hz => cuspPart_subset (t := t) hκ0 ⟨hu0.le, hu.le⟩ (fun x hx _ h => hp x hx h) ⟨hz.1, hz.2.1, hz.2.2⟩
  mem := hc
  smul_p := by
    -- the cusp part is not empty, so the horoball has a point `x`, and `c x` is in it too
    obtain ⟨z, hz⟩ : (cuspPart p u κ (κ * t)).Nonempty := by
      obtain ⟨g, hg, hgu⟩ := exists_frame hu hu0 p
      have hr : 0 < κ * t / 2 := by positivity
      exact ⟨g • btzPaperDev (κ * t / 2 / 2 + κ ^ 2 / (2 * (κ * t / 2)), κ * t / 2, 0), by
        rw [← hg, ← hgu, mem_cuspPart_smul_iff, btzPaperDev_mem_cuspPart_iff]; exact ⟨hr, by linarith, rfl⟩⟩
    obtain ⟨x, hx, h1, -⟩ := exists_kappaMap_eq hκ0 hu hu0 hp hz
    have h2 : minkB (linOf c x) u = minkB x u := by
      conv_lhs => rw [← hcu]
      exact minkB_linOf _ _ _
    rw [← hp x hx h1, ← he c hc x hx, hp x hx h1]
    exact hp _ (linOf_mem_hyperboloid c hx) (by rw [h2]; exact h1)
  lin_u := hcu
  ne_one := hc1
  stab := by
    -- `x ↦ κx + f(x)` is injective on `ℋ` and equivariant, so the statement comes down to `ℋ`
    rintro γ hγ ⟨_, ⟨z, hz, rfl⟩, hz'⟩
    obtain ⟨x, hx, h1, rfl⟩ := exists_kappaMap_eq hκ0 hu hu0 hp hz
    obtain ⟨y, hy, h2, h3⟩ := exists_kappaMap_eq hκ0 hu hu0 hp hz'
    have h4 : kappaMap κ f y = kappaMap κ f (linOf γ x) := h3.trans (smul_kappaMap (he γ hγ x hx) κ)
    rw [injOn_kappaMap hf hκ hy (linOf_mem_hyperboloid γ hx) h4] at h2
    exact hst γ hγ x hx h1 h2

/-- **Two cusps of `S_κ`**: if no element of `Γ` takes a point of the first horoball in the second, none takes a point of the first cusp part in the second. -/
theorem disjoint_cuspPart_kappa (hf : TangentBound f C) (hκ : √2 * C < κ) (hκ0 : 0 < κ)
    (he : ∀ γ ∈ Γ, ∀ x ∈ ℋ, f (linOf γ x) = γ • f x) (hu : 𝐐 u = 0) (hu0 : 0 < u.1)
    (hp : ∀ x ∈ ℋ, -minkB x u < t → f x = p) {p' u' : 𝕄} {t' : ℝ}
    (hu' : 𝐐 u' = 0) (hu0' : 0 < u'.1) (hp' : ∀ x ∈ ℋ, -minkB x u' < t' → f x = p')
    (hst : ∀ γ ∈ Γ, ∀ x ∈ ℋ, -minkB x u < t → t' ≤ -minkB (linOf γ x) u') :
    ∀ γ ∈ Γ, Disjoint (γ • cuspPart p u κ (κ * t)) (cuspPart p' u' κ (κ * t')) := by
  intro γ hγ
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ hz'
  obtain ⟨x, hx, h1, rfl⟩ := exists_kappaMap_eq hκ0 hu hu0 hp hz
  obtain ⟨y, hy, h2, h3⟩ := exists_kappaMap_eq hκ0 hu' hu0' hp' hz'
  have h4 : kappaMap κ f y = kappaMap κ f (linOf γ x) := h3.trans (smul_kappaMap (he γ hγ x hx) κ)
  rw [injOn_kappaMap hf hκ hy (linOf_mem_hyperboloid γ hx) h4] at h2
  exact (hst γ hγ x hx h1).not_gt h2

end Kappa

/-! ## 3. The fixed points -/

/-- **The tangency gives a fixed point** (l.1135, l.1192): a parabolic `φ` whose translation part is normal to the fixed line of `φ_L` fixes a point. In a null frame
`(u, e, w)` with `φ_L e = au + e`, `φ_L w = (a²/2)u + ae + w`, `a ≠ 0`, the translation part is `αu + βe`, with no `w`, and the point is
`−((α − βa/2)/a)e − (β/a)w`. -/
theorem exists_fixed_of_tangent {φ : isom 2} (hP : IsParabolic (linOf φ)) (hT : IsTangentTranslation φ) : ∃ p : 𝕄, φ • p = p := by
  obtain ⟨hA1, u, hu0, hq, hAu⟩ := exists_fixed_null_of_isParabolic (linOf_mem φ) hP
  obtain ⟨e, w, F⟩ := exists_isNullFrame2 hu0 hq
  have N := F.isNullRot2_of_fix (linOf_mem φ) hAu
  set a := -minkB (linOf φ e) w
  have ha0 : a ≠ 0 := fun h0 => hA1 (by rw [h0] at N; exact N.eq_one F)
  have hx := F.expand (trOf φ)
  rw [hT u hAu, neg_zero, zero_smul, add_zero] at hx
  set α := -minkB (trOf φ) w
  set β := minkB (trOf φ) e
  refine ⟨(-(α - β * a / 2) / a) • e + (-β / a) • w, ?_⟩
  rw [smul_eq_lin_add, map_add, map_smul, map_smul, N.he, N.hw, hx]
  have h1 : ((-(α - β * a / 2) / a) * a + (-β / a) * (a ^ 2 / 2) + α) = 0 := by field_simp; ring
  have h2 : (-β / a) * a + β = 0 := by field_simp; ring
  calc _ = ((-(α - β * a / 2) / a) * a + (-β / a) * (a ^ 2 / 2) + α) • u + ((-β / a) * a + β) • e +
        ((-(α - β * a / 2) / a) • e + (-β / a) • w) := by module
    _ = _ := by rw [h1, h2, zero_smul, zero_smul, zero_add, zero_add]

/-! ## 4. The function -/

/-- `χ`: `1` for `r ≤ T`, `0` for `r ≥ 2T`, smooth. -/
noncomputable def cut (T r : ℝ) : ℝ := Real.smoothTransition (2 - r / T)

theorem contDiff_cut (T : ℝ) : ContDiff ℝ ∞ (cut T) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const T))

theorem cut_nonneg (T r : ℝ) : 0 ≤ cut T r := Real.smoothTransition.nonneg _

theorem cut_one {T r : ℝ} (hT : 0 < T) (h : r ≤ T) : cut T r = 1 :=
  Real.smoothTransition.one_of_one_le (by have := (div_le_one hT).2 h; linarith)

theorem cut_zero {T r : ℝ} (hT : 0 < T) (h : 2 * T ≤ r) : cut T r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by have := (le_div_iff₀ hT).2 h; linarith)

theorem lt_of_cut_ne {T r : ℝ} (hT : 0 < T) (h : cut T r ≠ 0) : r < 2 * T := not_le.1 fun h' => h (cut_zero hT h')

/-- `f(x) = Σ_v χ(−⟨x, v⟩) P(v) / Σ_v χ(−⟨x, v⟩)`, `v` in `V`, a set of light-like vectors, `P(v)` a point for each. -/
noncomputable def pot (V : Set 𝕄) (P : 𝕄 → 𝕄) (T : ℝ) (x : 𝕄) : 𝕄 :=
  (∑ᶠ v : V, cut T (-minkB x v))⁻¹ • ∑ᶠ v : V, cut T (-minkB x v) • P v

variable {g s : ℕ} {ρ : SurfaceGroup g s →* isom 2} {u : Fin s → 𝕄} {P : 𝕄 → 𝕄} {T : ℝ}

/-- Near a point of `ℋ` the sums are on one finite set. -/
theorem exists_finset (hgs : 0 < 2 * (g : ℤ) - 2 + s) (h : IsAdmissible ρ) (hu : IsCuspVec ρ u) (hT : 0 < T) {x : 𝕄} (hx : x ∈ ℋ) :
    ∃ F : Finset (cuspVecs ρ u), ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ v : cuspVecs ρ u, cut T (-minkB y v) ≠ 0 → v ∈ F := by
  obtain ⟨U, hU, hF⟩ := exists_nhds_finite hgs h hu (isFutureTimelike_of_mem hx) (2 * T)
  refine ⟨(hF.preimage (f := (Subtype.val : cuspVecs ρ u → 𝕄)) Subtype.val_injective.injOn).toFinset, U, hU, fun y hy v hv => ?_⟩
  rw [Finite.mem_toFinset]
  exact ⟨v.2, y, hy, (lt_of_cut_ne hT hv).le⟩

/-- Two sums over `V` as sums over a finite set that has the support. -/
theorem sums_eq {V : Set 𝕄} {F : Finset V} {y : 𝕄} (hF : ∀ v : V, cut T (-minkB y v) ≠ 0 → v ∈ F) :
    (∑ᶠ v : V, cut T (-minkB y v)) = ∑ v ∈ F, cut T (-minkB y v) ∧
      (∑ᶠ v : V, cut T (-minkB y v) • P v) = ∑ v ∈ F, cut T (-minkB y v) • P v :=
  ⟨finsum_eq_sum_of_support_subset _ fun v hv => hF v hv,
    finsum_eq_sum_of_support_subset _ fun v hv => hF v fun h0 => hv (by show cut T _ • _ = _; rw [h0, zero_smul])⟩

/-- The denominator is positive at a point of one of the horoballs `{−⟨y, v⟩ ≤ T}`. -/
theorem den_pos (hT : 0 < T) {V : Set 𝕄} {F : Finset V} {y : 𝕄} (hF : ∀ v : V, cut T (-minkB y v) ≠ 0 → v ∈ F)
    (hy : ∃ v ∈ V, -minkB y v ≤ T) : 0 < ∑ v ∈ F, cut T (-minkB y v) := by
  obtain ⟨v, hv, hvT⟩ := hy
  have h1 : cut T (-minkB y ((⟨v, hv⟩ : V) : 𝕄)) = 1 := cut_one hT hvT
  exact Finset.sum_pos' (fun _ _ => cut_nonneg _ _) ⟨⟨v, hv⟩, hF _ (by rw [h1]; exact one_ne_zero), by rw [h1]; exact one_pos⟩

/-- `pot` is smooth at the points of `ℋ`. -/
theorem contDiffAt_pot (hgs : 0 < 2 * (g : ℤ) - 2 + s) (h : IsAdmissible ρ) (hu : IsCuspVec ρ u) (hT : 0 < T)
    (hcov : ∀ x ∈ ℋ, ∃ v ∈ cuspVecs ρ u, -minkB x v ≤ T) {x : 𝕄} (hx : x ∈ ℋ) : ContDiffAt ℝ ∞ (pot (cuspVecs ρ u) P T) x := by
  obtain ⟨F, U, hU, hF⟩ := exists_finset hgs h hu hT hx
  have e : pot (cuspVecs ρ u) P T =ᶠ[𝓝 x] fun y => (∑ v ∈ F, cut T (-minkB y v))⁻¹ • ∑ v ∈ F, cut T (-minkB y v) • P v := by
    filter_upwards [hU] with y hy
    rw [pot, (sums_eq (P := P) (hF y hy)).1, (sums_eq (hF y hy)).2]
  refine ContDiffAt.congr_of_eventuallyEq ?_ e
  have hc : ∀ v : 𝕄, ContDiff ℝ ∞ fun y : 𝕄 => cut T (-minkB y v) := fun v => (contDiff_cut T).comp
    ((contDiff_fst.mul contDiff_const).neg.add (contDiff_snd.inner ℝ contDiff_const)).neg
  have h1 : ContDiff ℝ ∞ fun y : 𝕄 => ∑ v ∈ F, cut T (-minkB y v) := ContDiff.sum fun v _ => hc v
  have h2 : ContDiff ℝ ∞ fun y : 𝕄 => ∑ v ∈ F, cut T (-minkB y v) • P v := ContDiff.sum fun v _ => (hc v).smul contDiff_const
  exact (h1.contDiffAt.inv (den_pos hT (hF x (mem_of_mem_nhds hU)) (hcov x hx)).ne').smul h2.contDiffAt

/-- `pot` is equivariant on `ℋ`, for the affine action on the values: the weights have sum `1`. -/
theorem pot_equivariant (hgs : 0 < 2 * (g : ℤ) - 2 + s) (h : IsAdmissible ρ) (hu : IsCuspVec ρ u) (hT : 0 < T)
    (hcov : ∀ x ∈ ℋ, ∃ v ∈ cuspVecs ρ u, -minkB x v ≤ T) (hP : ∀ v ∈ cuspVecs ρ u, ∀ γ, P (linOf (ρ γ) v) = ρ γ • P v)
    (γ : SurfaceGroup g s) {x : 𝕄} (hx : x ∈ ℋ) : pot (cuspVecs ρ u) P T (linOf (ρ γ) x) = ρ γ • pot (cuspVecs ρ u) P T x := by
  classical
  -- `v ↦ ρ_L(γ)v`, a bijection of the index set
  let σ : cuspVecs ρ u ≃ cuspVecs ρ u :=
    { toFun := fun v => ⟨linOf (ρ γ) v, lin_mem_cuspVecs v.2 γ⟩
      invFun := fun v => ⟨linOf (ρ γ⁻¹) v, lin_mem_cuspVecs v.2 γ⁻¹⟩
      left_inv := fun v => Subtype.ext (lin_inv_lin _ _)
      right_inv := fun v => Subtype.ext (lin_lin_inv _ _) }
  obtain ⟨F, U, hU, hF⟩ := exists_finset hgs h hu hT hx
  have hF := hF x (mem_of_mem_nhds hU)
  have hD := (den_pos hT hF (hcov x hx)).ne'
  have e1 : ∀ v, cut T (-minkB (linOf (ρ γ) x) (σ v)) = cut T (-minkB x v) := fun v => by
    show cut T (-minkB (linOf (ρ γ) x) (linOf (ρ γ) v)) = _; rw [minkB_linOf]
  have e2 : ∀ v, P (σ v) = ρ γ • P v := fun v => hP v v.2 γ
  have e3 : (∑ᶠ v : cuspVecs ρ u, cut T (-minkB (linOf (ρ γ) x) v)) = ∑ᶠ v : cuspVecs ρ u, cut T (-minkB x v) := by
    rw [← finsum_comp_equiv σ]; exact finsum_congr e1
  have e4 : (∑ᶠ v : cuspVecs ρ u, cut T (-minkB (linOf (ρ γ) x) v) • P v) = ∑ᶠ v : cuspVecs ρ u, cut T (-minkB x v) • ρ γ • P v := by
    rw [← finsum_comp_equiv σ]; exact finsum_congr fun v => by rw [e1, e2]
  rw [pot, pot, e3, e4, (sums_eq (P := P) hF).1, (sums_eq hF).2, (sums_eq (P := fun v => ρ γ • P v) hF).2]
  simp only [smul_eq_lin_add, smul_add, Finset.sum_add_distrib, map_smul, map_sum]
  rw [← Finset.sum_smul, smul_smul, inv_mul_cancel₀ hD, one_smul]

/-- `pot` is `P(v₀)` near a point `x` of `ℋ` where `v₀` is the one vector with `−⟨x, v⟩ ≤ 2T`. -/
theorem pot_eventuallyEq (hgs : 0 < 2 * (g : ℤ) - 2 + s) (h : IsAdmissible ρ) (hu : IsCuspVec ρ u) (hT : 0 < T) {x v₀ : 𝕄} (hx : x ∈ ℋ)
    (hv₀ : v₀ ∈ cuspVecs ρ u) (h0 : -minkB x v₀ < T) (hone : ∀ v ∈ cuspVecs ρ u, -minkB x v ≤ 2 * T → v = v₀) :
    pot (cuspVecs ρ u) P T =ᶠ[𝓝 x] fun _ => P v₀ := by
  obtain ⟨F, U, hU, hF⟩ := exists_finset hgs h hu hT hx
  have hc : ∀ v : 𝕄, Continuous fun y : 𝕄 => -minkB y v := fun v => by unfold minkB; fun_prop
  -- near `x` the finitely many other vectors stay out of the support
  have h1 : ∀ᶠ y in 𝓝 x, ∀ v ∈ F, (v : 𝕄) ≠ v₀ → 2 * T < -minkB y v :=
    (Finset.eventually_all F).2 fun v _ => by
      by_cases hv : (v : 𝕄) = v₀
      · exact Eventually.of_forall fun _ hn => absurd hv hn
      · have : 2 * T < -minkB x v := not_le.1 fun hle => hv (hone v v.2 hle)
        exact ((hc v).continuousAt.eventually (lt_mem_nhds this)).mono fun _ hy _ => hy
  filter_upwards [hU, h1, (hc v₀).continuousAt.eventually (gt_mem_nhds h0)] with y hy hy1 hy0
  have hs : ∀ v : cuspVecs ρ u, cut T (-minkB y v) ≠ 0 → v ∈ ({⟨v₀, hv₀⟩} : Finset (cuspVecs ρ u)) := fun v hv => by
    rw [Finset.mem_singleton]
    by_contra hne
    exact (hy1 v (hF y hy v hv) fun e => hne (Subtype.ext e)).not_ge (lt_of_cut_ne hT hv).le
  rw [pot, (sums_eq (P := P) hs).1, (sums_eq hs).2, Finset.sum_singleton, Finset.sum_singleton, cut_one hT (le_of_lt hy0), inv_one, one_smul, one_smul]

/-! ## 5. The potential, and the surface with its cusps -/

/-- **A smooth equivariant `f : ℋ → 𝕄`, constant near the cusps, with a bounded differential**, for an admissible `ρ`, `s ≥ 1`, `2g − 2 + s > 0`, any `uⱼ`
light-like fixed by `ρ_L(cⱼ)` and any `pⱼ` fixed by `ρ(cⱼ)`. In order: `f` is `C^∞` at the points of `ℋ`, equivariant, equal to `pⱼ` near each point of the horoball
`{−⟨x, uⱼ⟩ < t₀}`, and `|df(v)|ₓ ≤ C|v|`; these horoballs meet their translates by `⟨ρ(cⱼ)⟩` only, and not one another; and the smaller ones, `< t₀/2`, and a compact set
have translates that cover `ℋ`. -/
theorem exists_potential (hgs : 0 < 2 * (g : ℤ) - 2 + s) (hs : 0 < s) (h : IsAdmissible ρ) (hu : IsCuspVec ρ u) {p : Fin s → 𝕄}
    (hp : ∀ j, ρ (SurfaceGroup.c j) • p j = p j) :
    ∃ (f : 𝕄 → 𝕄) (C t₀ : ℝ), 0 < t₀ ∧ (∀ x ∈ ℋ, ContDiffAt ℝ ∞ f x) ∧ (∀ γ, ∀ x ∈ ℋ, f (linOf (ρ γ) x) = ρ γ • f x) ∧
      (∀ j, ∀ x ∈ ℋ, -minkB x (u j) < t₀ → f =ᶠ[𝓝 x] fun _ => p j) ∧ TangentBound f C ∧
      (∀ j, ∀ γ ∈ ρ.range, ∀ x ∈ ℋ, -minkB x (u j) < t₀ → -minkB (linOf γ x) (u j) < t₀ → γ ∈ Subgroup.zpowers (ρ (SurfaceGroup.c j))) ∧
      (∀ i j, i ≠ j → ∀ γ ∈ ρ.range, ∀ x ∈ ℋ, -minkB x (u i) < t₀ → t₀ ≤ -minkB (linOf γ x) (u j)) ∧
      ∃ K ⊆ ℋ, IsCompact K ∧ ∀ x ∈ ℋ, ∃ γ, linOf (ρ γ) x ∈ K ∨ ∃ j, -minkB (linOf (ρ γ) x) (u j) < t₀ / 2 := by
  obtain ⟨t, ht⟩ := exists_cusp_cover hgs hs h hu
  obtain ⟨P, -, hPj, hPe⟩ := exists_cuspPoint hgs h.faithful hu hp
  -- the end `T` of the plateau of `χ`: the horoballs `≤ T` cover
  set T := max t 1
  have hT : 0 < T := one_pos.trans_le (le_max_right _ _)
  have hcov : ∀ x ∈ ℋ, ∃ v ∈ cuspVecs ρ u, -minkB x v ≤ T := fun x hx => by
    obtain ⟨γ, j, hj⟩ := ht x hx
    exact ⟨_, ⟨j, γ, rfl⟩, hj.trans (le_max_left _ _)⟩
  -- `t₀`: in the horoballs `< t₀` one weight only is not `0`, and they are disjoint
  obtain ⟨t₁, ht₁, H1⟩ := exists_horoballs hgs h hu (2 * T)
  obtain ⟨t₂, ht₂, H2⟩ := exists_range_horoballs hgs h hu
  set t₀ := min (min t₁ t₂) (T / 2)
  have ht₀ : 0 < t₀ := by positivity
  obtain ⟨-, Hb, Hc⟩ := H2 t₀ ht₀ ((min_le_left _ _).trans (min_le_right _ _))
  have hsm : ∀ x ∈ ℋ, ContDiffAt ℝ ∞ (pot (cuspVecs ρ u) P T) x := fun x hx => contDiffAt_pot hgs h hu hT hcov hx
  have heq : ∀ γ, ∀ x ∈ ℋ, pot (cuspVecs ρ u) P T (linOf (ρ γ) x) = ρ γ • pot (cuspVecs ρ u) P T x :=
    fun γ x hx => pot_equivariant hgs h hu hT hcov hPe γ hx
  have hcst : ∀ j, ∀ x ∈ ℋ, -minkB x (u j) < t₀ → pot (cuspVecs ρ u) P T =ᶠ[𝓝 x] fun _ => p j := fun j x hx hxj => by
    rw [← hPj j]
    exact pot_eventuallyEq hgs h hu hT hx (mem_cuspVecs j) (hxj.trans_le ((min_le_right _ _).trans (by linarith)))
      ((H1 t₀ ((min_le_left _ _).trans (min_le_left _ _))).2 j x hx hxj)
  -- the compact rest: one period of each band `t₀/2 ≤ −⟨x, uⱼ⟩ ≤ T`
  choose K hKH hKc hK using fun j => exists_compact_period h hu j (half_pos ht₀) T
  have hrest : ∀ x ∈ ℋ, ∃ γ, linOf (ρ γ) x ∈ ⋃ j, K j ∨ ∃ j, -minkB (linOf (ρ γ) x) (u j) < t₀ / 2 := fun x hx => by
    obtain ⟨_, ⟨j, γ, rfl⟩, hj⟩ := hcov x hx
    have e : minkB (linOf (ρ γ⁻¹) x) (u j) = minkB x (linOf (ρ γ) (u j)) := by rw [← minkB_linOf (ρ γ), lin_lin_inv]
    rcases lt_or_ge (-minkB (linOf (ρ γ⁻¹) x) (u j)) (t₀ / 2) with h1 | h1
    · exact ⟨γ⁻¹, .inr ⟨j, h1⟩⟩
    · obtain ⟨n, hn⟩ := hK j _ (linOf_mem_hyperboloid _ hx) h1 (by rw [e]; exact hj)
      exact ⟨SurfaceGroup.c j ^ n * γ⁻¹, .inl (mem_iUnion.2 ⟨j, by rw [lin_mul]; exact hn⟩)⟩
  obtain ⟨C, hC⟩ := exists_tangentBound (Γ := ρ.range) (f := pot (cuspVecs ρ u) P T) (fun x hx => (hsm x hx).of_le (by simp))
    (by rintro _ ⟨γ, rfl⟩ x hx; exact heq γ x hx) (K := ⋃ j, K j) (U := {x | x ∈ ℋ ∧ ∃ j, -minkB x (u j) < t₀}) (iUnion_subset hKH) (isCompact_iUnion hKc)
    (fun x hx => ⟨hx.1, hx.2.elim fun j hj => ⟨p j, hcst j x hx.1 hj⟩⟩) (fun x hx => by
      obtain ⟨γ, hγ⟩ := hrest x hx
      exact ⟨ρ γ⁻¹, ⟨_, rfl⟩, _, hγ.imp id fun ⟨j, hj⟩ => ⟨linOf_mem_hyperboloid _ hx, j, hj.trans (half_lt_self ht₀)⟩, lin_inv_lin _ _⟩)
  exact ⟨_, C, t₀, ht₀, hsm, heq, hcst, hC, Hb, Hc, _, iUnion_subset hKH, isCompact_iUnion hKc, hrest⟩

/-- **The surface of an admissible representation, and its cusps**: `S = {κx + f(x)}`, points `pⱼ` fixed by the `ρ(cⱼ)`, `r₀ = κt₀`, with all the hypotheses of
`GX.CuspFillCauchy.exists_fill_cauchyCompact`. `ρ(Γ)` is free and proper on `S`, entire, acausal, null-saturated and invariant; `S` is smooth and space-like; at `uⱼ` it is
`pⱼ + κℋ` for `r < r₀`, with stabilizer `⟨ρ(cⱼ)⟩`; the `s` cusp parts are disjoint modulo `ρ(Γ)`; and the rest is compact modulo `ρ(Γ)`. -/
theorem exists_cusps (hgs : 0 < 2 * (g : ℤ) - 2 + s) (hs : 0 < s) (h : IsAdmissible ρ) (hu : IsCuspVec ρ u) :
    ∃ (S : Set 𝕄) (p : Fin s → 𝕄) (κ r₀ : ℝ), CCAction ρ.range S ∧ (∀ x ∈ S, CuspFillCauchy.EqAt ⊤ S x) ∧
      (∀ j, IsCusp ρ.range S (p j) (u j) κ r₀ (ρ (SurfaceGroup.c j))) ∧
      (Pairwise fun i j => ∀ γ ∈ ρ.range, Disjoint (γ • cuspPart (p i) (u i) κ r₀) (cuspPart (p j) (u j) κ r₀)) ∧
      ∃ K ⊆ S, IsCompact K ∧ ∃ r < r₀, ∀ x ∈ S, ∃ γ ∈ ρ.range, γ • x ∈ K ∨ ∃ j, γ • x ∈ cuspPart (p j) (u j) κ r := by
  choose p hp using fun j => exists_fixed_of_tangent (h.parabolic j) (h.tangent j)
  obtain ⟨f, C, t₀, ht₀, h1, h2, h3', h4, h6, h7, K, hK, hKc, hKr⟩ := exists_potential hgs hs h hu hp
  have h3 : ∀ j, ∀ x ∈ ℋ, -minkB x (u j) < t₀ → f x = p j := fun j x hx hxj => (h3' j x hx hxj).self_of_nhds
  have he : ∀ γ ∈ ρ.range, ∀ x ∈ ℋ, f (linOf γ x) = γ • f x := by rintro _ ⟨γ, rfl⟩ x hx; exact h2 γ x hx
  have hne : ∀ j, ρ (SurfaceGroup.c j) ≠ 1 := fun j h0 => (exists_fixed_null_of_isParabolic (linOf_mem _) (h.parabolic j)).1 (by rw [h0]; rfl)
  obtain ⟨p1, p2, p3⟩ := h.range_properties hs
  set κ := √2 * C + 1
  have hκ : √2 * C < κ := lt_add_one _
  have hκ0 : 0 < κ := (mul_nonneg (Real.sqrt_nonneg _) h4.nonneg).trans_lt hκ
  refine ⟨kappaSurface κ f, p, κ, κ * t₀, ccAction_kappa_of_discrete h4 hκ he p1 p2 p3, fun x _ => ?_,
    fun j => isCusp_kappa h4 hκ hκ0 he (hu.null j) (hu.fst_pos j) ht₀ (h3 j) ⟨_, rfl⟩ (hu.fix j) (hne j) (h6 j),
    fun i j hij => disjoint_cuspPart_kappa h4 hκ hκ0 he (hu.null i) (hu.fst_pos i) (h3 i) (hu.null j) (hu.fst_pos j) (h3 j) (h7 i j hij),
    kappaMap κ f '' K, image_mono hK, hKc.image_of_continuousOn fun x hx => ?_, κ * (t₀ / 2), mul_lt_mul_of_pos_left (half_lt_self ht₀) hκ0, ?_⟩
  · -- the equation of `S_κ`
    obtain ⟨F, e1, -, e2, e3⟩ := exists_equation h4 hκ (n := (⊤ : ℕ∞)) (by simp) h1
    exact ⟨F, e1.contDiffAt, e2 x, Eventually.of_forall e3⟩
  · exact ((continuousAt_id.const_smul κ).add (h1 x (hK hx)).continuousAt).continuousWithinAt
  · -- the compact rest, carried from `ℋ` to `S_κ`
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨γ, hγ⟩ := hKr x hx
    refine ⟨ρ γ, ⟨γ, rfl⟩, ?_⟩
    rw [smul_kappaMap (h2 γ x hx)]
    refine hγ.imp (mem_image_of_mem _) fun ⟨j, hj⟩ => ⟨j, ?_⟩
    have hy := linOf_mem_hyperboloid (ρ γ) hx
    refine (mem_cuspPart_iff (hu.null j) (hu.fst_pos j) hκ0).2 ⟨_, (isFutureTimelike_of_mem hy).1, minkQ_of_mem hy, mul_lt_mul_of_pos_left hj hκ0, ?_⟩
    rw [kappaMap, h3 j _ hy (hj.trans (half_lt_self ht₀)), add_comm]

/-- **The hypotheses at once**: `(g, s) = (0, 3)`, `GX.BTZAdm.LevelTwo.rep`, a group of level 2, with the conclusion of `exists_cusps`. -/
theorem instance_level_two : 0 < 2 * ((0 : ℕ) : ℤ) - 2 + (3 : ℕ) ∧ IsAdmissible LevelTwo.rep ∧ ∃ u, IsCuspVec LevelTwo.rep u ∧
    ∃ (S : Set 𝕄) (p : Fin 3 → 𝕄) (κ r₀ : ℝ), CCAction LevelTwo.rep.range S ∧ ∀ j, IsCusp LevelTwo.rep.range S (p j) (u j) κ r₀ (LevelTwo.rep (SurfaceGroup.c j)) := by
  obtain ⟨u, hu⟩ := exists_isCuspVec LevelTwo.isAdmissible_rep.1
  obtain ⟨S, p, κ, r₀, h1, -, h2, -⟩ := exists_cusps (by norm_num) (by norm_num) LevelTwo.isAdmissible_rep.1 hu
  exact ⟨by norm_num, LevelTwo.isAdmissible_rep.1, u, hu, S, p, κ, r₀, h1, h2⟩

end GX.CuspPotential
