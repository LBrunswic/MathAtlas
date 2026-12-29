import GX.BTZ.IsomFamily

/-!
# `GX.BTZ.IsomStrong` — btz § 1.3.1: `btzprop:isom_strong` for every `𝔼_α`, `α ≥ 0`

Target T-btz-isom-strong-family (`roadmap/roadmap.toml`). `papers/btz/legacy/labeled/BTZ_1.tex`.
**0 `sorry`**, standard axioms.

* **`btzprop:isom_strong`** — l.468–475: `btzprop_isom_strong`, for all `α, β ∈ ℝ₊`, `α ≠ 2π`.

> Let $\alpha,\beta\in \R_+$ with $\alpha\neq 2\pi$, and let $\U$ be an open connected subset of
> $\E^{1,2}_\alpha$ containing a singular point and let $\phi:\reg(\U)\rightarrow \E^{1,2}_\beta$
> be a $\mass{}$-morphism. If $\phi$ is a injective then $\alpha=\beta$ and $\phi$ is the
> restriction of an element of $\isom(\E^{1,2}_\alpha)$. (l.468–475)

Nothing is asked of `φ` at the axis. The models, `isom(𝔼_α)` and the coordinates are those of
`GX.BTZ.IsomFamily`.

## The proof

Not the printed one, which extends `φ` to the axis by the causal order. A box about a singular point
is, off the axis, a convex set of log-polar coordinates, kept by all the turns `w ↦ w + is`.

1. `GX.cyl_lift`: `φ` lifts to the cylinders, `D_β L = g D_α`, `g ∈ Isom₀(𝕄)`, and a turn by `α`
   (`2π` if `α = 0`) is carried by one deck element `k` of `𝔼_β` (`2π`: no lift, `𝔼_{2π} = 𝕄`).
2. `lift_period_false`: for `α > 0`, `α ≠ 2π`, the lift does not close up after a turn by `2π`.
   If it did, `2π = jα` by injectivity, so `kʲ = 1`, `k = 1`, and `D_α` has the period `α`: `α ∈ 2πℤ`.
3. `β = 0 < α`: `D₀` is injective, so the lift closes up (`lift_massive_btz_false`).
4. `α, β > 0`, `β ≠ 2π`: `g` sends the box off the axis into the complement of the axis `Δ`. If it
   sends the full box there, the image is convex, a linear function is negative on it, the angle
   cannot go half a turn, and the lift closes up (`lift_two_pi_of_avoid`). If not, `g` keeps `Δ`
   (`axis_dichotomy`), `L` is a rotation-translation, `α = kβ`, and `k = 1` by injectivity
   (`lift_massive`).
5. `α = 0 < β`: the turns of `𝔼_β` keep `t`; three points of `𝔼₀` one turn apart have the second
   difference `8π² r u`, `u` light-like, whose image has a positive `t` (`lift_btz_massive_false`).
6. `β = 2π`: `φ` is `g D_α` on the cylinder. For `α > 0`, `α ∈ 2πℤ` and `2π ∈ αℤ` by injectivity, so
   `α = 2π`; for `α = 0`, `D₀` is injective and `φ` has the period `2π` (`twoPi_false`).
7. `α = β = 0`: `GX.btzE0_localUnique_core_of_region`.

Then `IsAEMorphism.eq_of_eqOn` on `reg(𝒰)`, which is connected (`isConnected_regOpens`).

## Hypothesis checklist

| paper | here |
|---|---|
| `α, β ∈ ℝ₊` | ✓ `α β : ℝ≥0`, `β = 2π` included |
| `α ≠ 2π` | ✓ (implied by the singular point: `𝔼_{2π}` has none, `reg_twoPi`) |
| `𝒰 ⊆ 𝔼_α` open, connected, with a singular point | ✓ |
| `reg(𝒰)` | ✓ `regOpens U`, the image of `Reg` of `𝒰` with its induced structure (`coe_regOpens`) |
| `φ` an `𝕄`-morphism | ✓ `IsEMorphism`: continuous, with values in `reg(𝔼_β)`, in the charts an element of `Isom₀(𝕄)` near every point; SCOPE (a) |
| `φ` injective | ✓ |
| `isom(𝔼_α)` (l.372) | ✓ `isomE` |

Instances: `exists_instance`.

## SCOPE (disclosed)

* (a) `𝔼_β` is a singular `𝕄`-manifold, and an `𝕄`-morphism is defined on `𝕄`-manifolds, so `φ`
  takes its values in `reg(𝔼_β)`, which is `𝔼_β` itself for `β = 2π`. On `reg(𝒰)` this is the same as an
  a.e. `𝕄`-morphism (l.359) with values in `reg(𝔼_β)` (`isEMorphism_iff`), or an a.e. `𝕄`-morphism
  which is a local homeomorphism (`isEMorphism_iff_isLocalHomeomorph`). An injective a.e.
  `𝕄`-morphism `reg(𝒰) → 𝔼_β` is one: it is an open embedding, a theorem
  (`GX.EGeZeroExtensions.isEmbedding_iff_injective`); the printed
  proof takes `φ` for a local homeomorphism (l.481).
* (b) Injectivity is needed (by hand): `𝔼_{2β} → 𝔼_β`, `(t, r, θ) ↦ (t, r, 2θ)`,
  `β > 0`, `β ≠ π`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace GX

namespace IsomStrong

open Set Filter Topology Function TopologicalSpace Complex
open scoped Real NNReal
open IsomFamily

attribute [local instance] btzE0Structure

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2

/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

/-! ## 1. Turns in the log-polar box -/

section Turns

/-- The turn by the angle `s`, in log-polar coordinates. -/
noncomputable def turn (w : ℂ × ℝ) (s : ℝ) : ℂ × ℝ := w + ((s : ℂ) * I, 0)

theorem turn_zero (w : ℂ × ℝ) : turn w 0 = w := by
  simp [turn, Prod.mk_zero_zero]

theorem turn_turn (w : ℂ × ℝ) (s s' : ℝ) : turn (turn w s) s' = turn w (s + s') := by
  simp only [turn, add_assoc, Prod.mk_add_mk, add_zero, ofReal_add, add_mul]

theorem turn_mem {c t₀ δ : ℝ} {w : ℂ × ℝ} (hw : w ∈ e0Box c t₀ δ) (s : ℝ) :
    turn w s ∈ e0Box c t₀ δ := mem_e0Box_add hw s

theorem continuous_turn (w : ℂ × ℝ) : Continuous (turn w) :=
  continuous_const.add (((continuous_ofReal).mul continuous_const).prodMk continuous_const)

theorem e0BoxSec_turn (w : ℂ × ℝ) (s : ℝ) :
    e0BoxSec (turn w s) = (GammaA.ofInt 1 : GammaA s) • e0BoxSec w := e0BoxSec_add_period s w

theorem smul_θ {α : ℝ} (k : GammaA α) {y : DInfty × ℝ} (hy : y ∈ cylPos ℝ) :
    (k • y).1.θ = y.1.θ + k.toInt * α := by
  rw [DInfty.smul_prod_def, DInfty.smul_def, DInfty.rot_of_pos hy]

theorem e0BoxSec_turn_θ (w : ℂ × ℝ) (s : ℝ) :
    (e0BoxSec (turn w s)).1.θ = (e0BoxSec w).1.θ + s := by
  rw [e0BoxSec_turn, smul_θ _ (e0BoxSec_mem w), GammaA.toInt_ofInt]; simp

/-- Two points of the box that differ by a turn have one image in `Γ_α\(𝔻_∞ × ℝ)` only if the turn
is a multiple of `α`. -/
theorem exists_int_of_orbitMk_turn {α : ℝ} {w : ℂ × ℝ} {s : ℝ}
    (h : orbitMk (GammaA α) (e0BoxSec (turn w s)) = orbitMk (GammaA α) (e0BoxSec w)) :
    ∃ j : ℤ, s = j * α := by
  obtain ⟨j, hj⟩ := exists_smul_eq_of_orbitMk_eq (Γ := GammaA α) h.symm
  refine ⟨j.toInt, ?_⟩
  have h1 := congrArg (fun y : DInfty × ℝ => y.1.θ) hj
  simp only [smul_θ j (e0BoxSec_mem w), e0BoxSec_turn_θ] at h1
  linarith

theorem massDevM_turn (w : ℂ × ℝ) (s : ℝ) :
    massDevM (e0BoxSec (turn w s)) = massRot s • massDevM (e0BoxSec w) := by
  rw [e0BoxSec_turn, massDevM_smul, GammaA.toInt_ofInt, Int.cast_one, one_mul]

theorem massDevM_turn_two_pi (w : ℂ × ℝ) :
    massDevM (e0BoxSec (turn w (2 * π))) = massDevM (e0BoxSec w) := by
  rw [massDevM_turn, massRot_smul]
  refine Prod.ext rfl ?_
  simp

/-- The massive developing map takes one value at two points that differ by a turn only if the turn
is a multiple of `2π`. -/
theorem exists_int_of_massDevM_turn {w : ℂ × ℝ} {s : ℝ}
    (h : massDevM (e0BoxSec (turn w s)) = massDevM (e0BoxSec w)) : ∃ m : ℤ, s = m * (2 * π) := by
  rw [massDevM_turn, massRot_smul] at h
  have h2 := congrArg (fun v : 𝐗 => massRepr.symm v.2) h
  simp only [LinearIsometryEquiv.symm_apply_apply, Circle.coe_exp, massDevM] at h2
  refine exists_int_of_exp_mul_eq ?_ h2
  rw [ne_eq, ← norm_eq_zero, DInfty.norm_cplx]
  exact (e0BoxSec_mem w).ne'

/-- `α ∈ 2πℤ` and `2π ∈ αℤ`, `α > 0`: `α = 2π`. -/
theorem eq_two_pi_of_ints {α : ℝ} (hα : 0 < α) {m j : ℤ} (h1 : α = m * (2 * π))
    (h2 : 2 * π = j * α) : α = 2 * π := by
  have hπ := Real.two_pi_pos
  have h3 : (m * j : ℝ) = 1 := by
    have : (m * j : ℝ) * α = 1 * α := by rw [mul_assoc, ← h2, ← h1, one_mul]
    exact mul_right_cancel₀ hα.ne' this
  have h4 : m * j = 1 := by exact_mod_cast h3
  have hm : 0 < m := by
    have : (0 : ℝ) < m := by
      by_contra h; push Not at h; nlinarith
    exact_mod_cast this
  have h5 : m = 1 := by
    have := Int.le_of_dvd one_pos ⟨j, h4.symm⟩
    omega
  rw [h1, h5]; simp

end Turns

/-! ## 2. The lift in the box -/

section Lift

variable {α α₂ c t₀ δ : ℝ} {D₂ : DInfty × ℝ → 𝐗} {g : 𝐆} {L : e0Box c t₀ δ → DInfty × ℝ}

/-- **A lift that closes up after a turn by `2π`** contradicts the injectivity, `α > 0`, `α ≠ 2π`:
`2π = jα`; the deck element `k` of the turn `α` has `kʲ = 1`, so it is trivial, and `α ∈ 2πℤ`. -/
theorem lift_period_false (hα : 0 < α) (hα' : α ≠ 2 * π) (hα₂ : α₂ ≠ 0) {k : GammaA α₂}
    (hLP : ∀ a, L a ∈ cylPos ℝ) (hLD : ∀ a, D₂ (L a) = g • massDevM (e0BoxSec a.1))
    (hdeck : ∀ a : e0Box c t₀ δ, L ⟨turn a.1 α, turn_mem a.2 α⟩ = k • L a)
    (a₀ : e0Box c t₀ δ) (h2 : L ⟨turn a₀.1 (2 * π), turn_mem a₀.2 _⟩ = L a₀)
    (hinj : ∀ s, L ⟨turn a₀.1 s, turn_mem a₀.2 s⟩ = L a₀ → ∃ j : ℤ, s = j * α) : False := by
  have hπ := Real.two_pi_pos
  obtain ⟨j, hj⟩ := hinj _ h2
  have hj0 : 0 < j := by
    have : (0 : ℝ) < j := by
      by_contra h; push Not at h; nlinarith
    exact_mod_cast this
  have hn : ∀ n : ℕ, (L ⟨turn a₀.1 (n * α), turn_mem a₀.2 _⟩).1.θ =
      (L a₀).1.θ + n * (k.toInt * α₂) := by
    intro n
    induction n with
    | zero =>
      have : (⟨turn a₀.1 ((0 : ℕ) * α), turn_mem a₀.2 _⟩ : e0Box c t₀ δ) = a₀ :=
        Subtype.ext (by simp [turn_zero])
      rw [this]; simp
    | succ n ih =>
      have : (⟨turn a₀.1 ((n + 1 : ℕ) * α), turn_mem a₀.2 _⟩ : e0Box c t₀ δ) =
          ⟨turn (turn a₀.1 (n * α)) α, turn_mem (turn_mem a₀.2 _) α⟩ :=
        Subtype.ext (by
          show turn _ _ = turn (turn _ _) _
          rw [turn_turn]; congr 1; push_cast; ring)
      rw [this, hdeck ⟨turn a₀.1 (n * α), turn_mem a₀.2 _⟩, smul_θ _ (hLP _), ih]
      push_cast; ring
  have hk : k = 1 := by
    apply GammaA.eq_one_of_toInt_eq_zero
    have h3 := hn j.toNat
    have hjn : ((j.toNat : ℕ) : ℝ) = j := by exact_mod_cast Int.toNat_of_nonneg hj0.le
    have : (⟨turn a₀.1 ((j.toNat : ℕ) * α), turn_mem a₀.2 _⟩ : e0Box c t₀ δ) =
        ⟨turn a₀.1 (2 * π), turn_mem a₀.2 _⟩ := Subtype.ext (by
          show turn _ _ = turn _ _
          rw [hjn, ← hj])
    rw [this, h2, hjn] at h3
    have h4 : (j : ℝ) * (k.toInt * α₂) = 0 := by linarith
    have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast hj0.ne'
    have h5 := ((mul_eq_zero.1 h4).resolve_left hj')
    exact_mod_cast (mul_eq_zero.1 h5).resolve_right hα₂
  have h6 := hdeck a₀
  rw [hk, one_smul] at h6
  have h7 : massDevM (e0BoxSec (turn a₀.1 α)) = massDevM (e0BoxSec a₀.1) := by
    have e1 := hLD ⟨turn a₀.1 α, turn_mem a₀.2 α⟩
    rw [h6, hLD] at e1
    exact (MulAction.injective g e1).symm
  obtain ⟨m, hm⟩ := exists_int_of_massDevM_turn h7
  exact hα' (eq_two_pi_of_ints hα hm hj)

/-- Two points of `{r > 0}` with one image under the massive developing map: `r` and `t` agree, and
the angles differ by a multiple of `2π`. -/
theorem massDevM_eq_imp {y y' : DInfty × ℝ} (hy' : y' ∈ cylPos ℝ)
    (h : massDevM y = massDevM y') :
    y.2 = y'.2 ∧ y.1.r = y'.1.r ∧ ∃ n : ℤ, y.1.θ = y'.1.θ + n * (2 * π) := by
  have h1 : y.2 = y'.2 := congrArg Prod.fst h
  have h2 : DInfty.cplx (2 * π) y.1 = DInfty.cplx (2 * π) y'.1 :=
    massRepr.injective (congrArg Prod.snd h)
  have hr : y.1.r = y'.1.r := by
    rw [← DInfty.norm_cplx (2 * π) y.1, h2, DInfty.norm_cplx]
  refine ⟨h1, hr, ?_⟩
  rw [cplx_two_pi, cplx_two_pi, hr] at h2
  have hr0 : (y'.1.r : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hy')
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ hr0 h2)
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  linarith

/-- The full box `{|t − t₀| < δ, r < e^c}` of `𝕄`, the axis included. -/
def fullBox (c t₀ δ : ℝ) : Set 𝐗 := {v | dist v.1 t₀ < δ ∧ ‖v.2‖ < Real.exp c}

theorem isOpen_fullBox (c t₀ δ : ℝ) : IsOpen (fullBox c t₀ δ) :=
  (isOpen_lt (continuous_fst.dist continuous_const) continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)

theorem convex_fullBox (c t₀ δ : ℝ) : Convex ℝ (fullBox c t₀ δ) := by
  have h : fullBox c t₀ δ = Metric.ball t₀ δ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin 2))
      (Real.exp c) := by
    ext v; simp [fullBox, Metric.mem_ball]
  rw [h]; exact (convex_ball _ _).prod (convex_ball _ _)

theorem massDevM_mem_fullBox {w : ℂ × ℝ} (hw : w ∈ e0Box c t₀ δ) :
    massDevM (e0BoxSec w) ∈ fullBox c t₀ δ := by
  refine ⟨hw.2, ?_⟩
  show ‖massRepr _‖ < _
  rw [LinearIsometryEquiv.norm_map, DInfty.norm_cplx, e0BoxSec_r]
  exact Real.exp_lt_exp.2 hw.1

/-- Off the axis the full box is developed by the log-polar box. -/
theorem exists_of_mem_fullBox {v : 𝐗} (hv : v ∈ fullBox c t₀ δ) (h0 : v.2 ≠ 0) :
    ∃ w ∈ e0Box c t₀ δ, massDevM (e0BoxSec w) = v := by
  set z := massRepr.symm v.2 with hz
  have hz0 : z ≠ 0 := by
    rw [hz, ne_eq, LinearIsometryEquiv.map_eq_zero_iff]; exact h0
  have hn : ‖z‖ = ‖v.2‖ := LinearIsometryEquiv.norm_map _ _
  refine ⟨(log z, v.1), ⟨?_, hv.1⟩, Prod.ext rfl ?_⟩
  · show (log z).re < c
    rw [log_re, hn, ← Real.log_exp c]
    exact Real.log_lt_log (norm_pos_iff.2 h0) hv.2
  · show massRepr (DInfty.cplx (2 * π) (e0BoxSec (log z, v.1)).1) = v.2
    rw [cplx_two_pi, e0BoxSec_r, e0BoxSec_θ]
    have : ((Real.exp (log z).re : ℝ) : ℂ) * cexp (((log z).im : ℂ) * I) = z := by
      rw [ofReal_exp, ← Complex.exp_add, re_add_im, exp_log hz0]
    show massRepr (((Real.exp (log z).re : ℝ) : ℂ) * cexp (((log z).im : ℂ) * I)) = v.2
    rw [this, hz, LinearIsometryEquiv.apply_symm_apply]

/-- **The dichotomy**: `g` sends the box off the axis into the complement of the axis `Δ`; then
either `g` sends two points of the axis to it, or `g` sends the full box into the complement of
`Δ`. -/
theorem axis_dichotomy (hg : ∀ w ∈ e0Box c t₀ δ, (g • massDevM (e0BoxSec w)).2 ≠ 0) :
    (∃ s₁ s₂ : ℝ, s₁ ≠ s₂ ∧ (g • ((s₁, 0) : 𝐗)).2 = 0 ∧ (g • ((s₂, 0) : 𝐗)).2 = 0) ∨
      ∀ v ∈ fullBox c t₀ δ, (g • v).2 ≠ 0 := by
  by_contra H
  push Not at H
  obtain ⟨H1, v, hv, hgv⟩ := H
  have hax : ∀ v ∈ fullBox c t₀ δ, (g • v).2 = 0 → v.2 = 0 := by
    intro v hv h
    by_contra h0
    obtain ⟨w, hw, rfl⟩ := exists_of_mem_fullBox hv h0
    exact hg w hw h
  -- a nearby point of the axis of the target
  have hc : ContinuousAt (fun η : ℝ => g⁻¹ • (g • v + ((η, 0) : 𝐗))) 0 :=
    ((continuous_const_smul g⁻¹).comp
      (continuous_const.add (continuous_id.prodMk continuous_const))).continuousAt
  have h0 : g⁻¹ • (g • v + ((0, 0) : 𝐗)) = v := by
    rw [show ((0, 0) : 𝐗) = 0 from rfl, add_zero, inv_smul_smul]
  have hev : ∀ᶠ η : ℝ in 𝓝 0, g⁻¹ • (g • v + ((η, 0) : 𝐗)) ∈ fullBox c t₀ δ :=
    hc.eventually ((isOpen_fullBox c t₀ δ).mem_nhds (by simpa only [h0] using hv))
  obtain ⟨η, hη, hη0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {0}ᶜ))).exists (f := 𝓝[≠] (0 : ℝ))
  set v' := g⁻¹ • (g • v + ((η, 0) : 𝐗)) with hv'
  have hgv' : g • v' = g • v + ((η, 0) : 𝐗) := smul_inv_smul _ _
  have h2' : (g • v').2 = 0 := by rw [hgv']; simp [hgv]
  have e1 : v = (v.1, 0) := Prod.ext rfl (hax v hv hgv)
  have e2 : v' = (v'.1, 0) := Prod.ext rfl (hax v' hη h2')
  refine H1 v.1 v'.1 (fun h => hη0 ?_) (by rw [← e1]; exact hgv) (by rw [← e2]; exact h2')
  have e3 : v = v' := by rw [e1, e2, h]
  rw [← e3] at hgv'
  have := congrArg Prod.fst hgv'
  simpa using this

/-- **If `g` sends the full box into the complement of `Δ`, the lift closes up after a turn by
`2π`**: the image is convex, so a linear function on the plane is negative on it, and the angle of
the lift cannot go half a turn. -/
theorem lift_two_pi_of_avoid (hLc : Continuous L) (hLP : ∀ a, L a ∈ cylPos ℝ)
    (hLD : ∀ a, massDevM (L a) = g • massDevM (e0BoxSec a.1))
    (hg : ∀ v ∈ fullBox c t₀ δ, (g • v).2 ≠ 0) (a₀ : e0Box c t₀ δ) :
    L ⟨turn a₀.1 (2 * π), turn_mem a₀.2 _⟩ = L a₀ := by
  set pr : 𝐗 →ᵃ[ℝ] ℂ := ((massRepr.symm.toLinearEquiv.toLinearMap ∘ₗ
    LinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2))).toAffineMap).comp (g.1 : 𝐗 ≃ᵃ[ℝ] 𝐗).toAffineMap
    with hpr
  have hprv : ∀ v, pr v = massRepr.symm (g • v).2 := fun v => rfl
  have hopen : IsOpen (pr '' fullBox c t₀ δ) := by
    have : IsOpenMap pr := by
      have h : (pr : 𝐗 → ℂ) = massRepr.symm ∘ Prod.snd ∘ fun v : 𝐗 => g • v := funext hprv
      rw [h]
      exact massRepr.symm.toHomeomorph.isOpenMap.comp
        (isOpenMap_snd.comp (Homeomorph.smul g).isOpenMap)
    exact this _ (isOpen_fullBox c t₀ δ)
  have h0 : (0 : ℂ) ∉ pr '' fullBox c t₀ δ := by
    rintro ⟨v, hv, h⟩
    rw [hprv, LinearIsometryEquiv.map_eq_zero_iff] at h
    exact hg v hv h
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point ((convex_fullBox c t₀ δ).affine_image pr)
    hopen h0
  -- the angle of the lift along the turn
  set ℓ : ℝ → DInfty × ℝ := fun s => L ⟨turn a₀.1 s, turn_mem a₀.2 s⟩ with hℓ
  have hℓc : Continuous ℓ := hLc.comp ((continuous_turn a₀.1).subtype_mk _)
  have hθc : Continuous fun s => (ℓ s).1.θ :=
    DInfty.continuousOn_θ'.comp_continuous (continuous_fst.comp hℓc) fun s => hLP _
  have hneg : ∀ s, f (cexp ((ℓ s).1.θ * I)) < 0 := by
    intro s
    have h1 : f (pr (massDevM (e0BoxSec (turn a₀.1 s)))) < f 0 :=
      hf _ ⟨_, massDevM_mem_fullBox (turn_mem a₀.2 s), rfl⟩
    have h2 : pr (massDevM (e0BoxSec (turn a₀.1 s))) =
        ((ℓ s).1.r : ℂ) * cexp ((ℓ s).1.θ * I) := by
      rw [hprv, ← hLD ⟨turn a₀.1 s, turn_mem a₀.2 s⟩]
      show massRepr.symm (massRepr _) = _
      rw [LinearIsometryEquiv.symm_apply_apply, cplx_two_pi]
    rw [h2, ← real_smul, map_smul, map_zero, smul_eq_mul] at h1
    have hr : 0 < (ℓ s).1.r := hLP _
    by_contra h
    push Not at h
    exact absurd h1 (not_lt.2 (mul_nonneg hr.le h))
  have hℓ0 : ℓ 0 = L a₀ := congrArg L (Subtype.ext (turn_zero _))
  have hD : massDevM (ℓ (2 * π)) = massDevM (ℓ 0) := by
    rw [hℓ0, hLD, hLD]
    exact congrArg _ (massDevM_turn_two_pi _)
  obtain ⟨h1, h2, n, hn⟩ := massDevM_eq_imp (hLP _) hD
  have hopp : ∀ x : ℝ, f (cexp (((x + π : ℝ) : ℂ) * I)) = -f (cexp (x * I)) := by
    intro x
    rw [← map_neg]; congr 1
    push_cast
    rw [add_mul, Complex.exp_add, exp_pi_mul_I, mul_neg_one]
  have hopp' : ∀ x : ℝ, f (cexp (((x - π : ℝ) : ℂ) * I)) = -f (cexp (x * I)) := by
    intro x
    have := hopp (x - π)
    rw [sub_add_cancel] at this
    rw [this, neg_neg]
  have hπ := Real.pi_pos
  have hn0 : n = 0 := by
    by_contra hne
    have hivt := intermediate_value_uIcc (a := 0) (b := 2 * π) hθc.continuousOn
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
      obtain ⟨s, -, hs⟩ := hivt (show (ℓ 0).1.θ - π ∈ _ by
        rw [mem_uIcc]; right; constructor <;> nlinarith)
      have h3 := hneg s
      rw [show (ℓ s).1.θ = (ℓ 0).1.θ - π from hs, hopp'] at h3
      linarith [hneg 0]
    · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hgt
      obtain ⟨s, -, hs⟩ := hivt (show (ℓ 0).1.θ + π ∈ _ by
        rw [mem_uIcc]; left; constructor <;> nlinarith)
      have h3 := hneg s
      rw [show (ℓ s).1.θ = (ℓ 0).1.θ + π from hs, hopp] at h3
      linarith [hneg 0]
  rw [← hℓ0]
  show ℓ (2 * π) = ℓ 0
  exact Prod.ext (DInfty.ext h2 (by rw [hn, hn0, Int.cast_zero, zero_mul, add_zero])) h1

/-- **Massive to massive**: a lift with injectivity has `α = α₂` and is a rotation-translation. -/
theorem lift_massive (hα : 0 < α) (hα' : α ≠ 2 * π) (hα₂ : 0 < α₂) {k : GammaA α₂}
    (hLc : Continuous L) (hLP : ∀ a, L a ∈ cylPos ℝ)
    (hLD : ∀ a, massDevM (L a) = g • massDevM (e0BoxSec a.1))
    (hdeck : ∀ a : e0Box c t₀ δ, L ⟨turn a.1 α, turn_mem a.2 α⟩ = k • L a)
    (hinj : ∀ (a : e0Box c t₀ δ) s, orbitMk (GammaA α₂) (L ⟨turn a.1 s, turn_mem a.2 s⟩) =
      orbitMk (GammaA α₂) (L a) → ∃ j : ℤ, s = j * α) (a₀ : e0Box c t₀ δ) :
    α = α₂ ∧ ∃ γ τ : ℝ, ∀ a, L a = (DInfty.rot γ (e0BoxSec a.1).1, (e0BoxSec a.1).2 + τ) := by
  have hoff : ∀ w ∈ e0Box c t₀ δ, (g • massDevM (e0BoxSec w)).2 ≠ 0 := by
    intro w hw h
    rw [← hLD ⟨w, hw⟩] at h
    have h1 : DInfty.cplx (2 * π) (L ⟨w, hw⟩).1 = 0 :=
      (LinearIsometryEquiv.map_eq_zero_iff massRepr).1 h
    rw [← norm_eq_zero, DInfty.norm_cplx] at h1
    exact (hLP ⟨w, hw⟩).ne' h1
  rcases axis_dichotomy hoff with ⟨s₁, s₂, hs, h1, h2⟩ | hav
  swap
  · exact (lift_period_false hα hα' hα₂.ne' hLP hLD hdeck a₀
      (lift_two_pi_of_avoid hLc hLP hLD hav a₀) fun s hs => hinj a₀ s (by rw [hs])).elim
  obtain ⟨τ, γ, hg⟩ := isom_eq_of_timeAxis g hs h1 h2
  haveI : PreconnectedSpace (e0Box c t₀ δ) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_e0Box _ _ _).isPreconnected
  obtain ⟨γ', -, hL⟩ := mass_lift_eq_rot hLc hLP (fun a => by rw [hLD, hg]) a₀
  have hθ : ∀ a, (L a).1.θ = (e0BoxSec a.1).1.θ + γ' := fun a => by
    rw [hL, DInfty.rot_of_pos (e0BoxSec_mem _)]
  refine ⟨?_, γ', τ, hL⟩
  have hk : α = k.toInt * α₂ := by
    have h := congrArg (fun y : DInfty × ℝ => y.1.θ) (hdeck a₀)
    simp only [smul_θ k (hLP a₀), hθ, e0BoxSec_turn_θ] at h
    linarith
  obtain ⟨j, hj⟩ := hinj a₀ α₂ (by
    have : L ⟨turn a₀.1 α₂, turn_mem a₀.2 α₂⟩ = (GammaA.ofInt 1 : GammaA α₂) • L a₀ := by
      rw [hL, hL]
      refine Prod.ext (DInfty.ext ?_ ?_) ?_
      · simp only [e0BoxSec_turn, DInfty.smul_prod_def, DInfty.smul_def, DInfty.rot_r]
      · rw [smul_θ _ (by show 0 < (DInfty.rot _ _).r; rw [DInfty.rot_r]; exact e0BoxSec_mem _),
          DInfty.rot_of_pos (e0BoxSec_mem _), DInfty.rot_of_pos (e0BoxSec_mem _)]
        show (e0BoxSec (turn a₀.1 α₂)).1.θ + γ' = (e0BoxSec a₀.1).1.θ + γ' + _
        rw [e0BoxSec_turn_θ, GammaA.toInt_ofInt]; push_cast; ring
      · simp only [e0BoxSec_turn, DInfty.smul_prod_def]
    rw [this, orbitMk_smul])
  have h3 : ((k.toInt * j : ℤ) : ℝ) = 1 := by
    have : (k.toInt * j : ℝ) * α = 1 * α := by
      rw [one_mul]
      calc (k.toInt * j : ℝ) * α = k.toInt * (j * α) := by ring
        _ = α := by rw [← hj, ← hk]
    push_cast
    exact mul_right_cancel₀ hα.ne' this
  have h4 : k.toInt * j = 1 := by exact_mod_cast h3
  have hkp : 0 < k.toInt := by
    have : (0 : ℝ) < k.toInt := by
      by_contra h; push Not at h; nlinarith
    exact_mod_cast this
  have h5 : k.toInt = 1 := by
    have := Int.le_of_dvd one_pos ⟨j, h4.symm⟩
    omega
  rw [hk, h5]; simp

/-- **Massive to extreme BTZ is impossible**: `D₀` is injective, so the lift closes up after a turn
by `2π`. -/
theorem lift_massive_btz_false (hα : 0 < α) (hα' : α ≠ 2 * π) {k : GammaA (2 * π)}
    (hLP : ∀ a, L a ∈ cylPos ℝ)
    (hLD : ∀ a, btzDevM 0 btzV0 (L a) = g • massDevM (e0BoxSec a.1))
    (hdeck : ∀ a : e0Box c t₀ δ, L ⟨turn a.1 α, turn_mem a.2 α⟩ = k • L a)
    (hinj : ∀ (a : e0Box c t₀ δ) s, orbitMk (GammaA (2 * π)) (L ⟨turn a.1 s, turn_mem a.2 s⟩) =
      orbitMk (GammaA (2 * π)) (L a) → ∃ j : ℤ, s = j * α) (a₀ : e0Box c t₀ δ) : False := by
  refine lift_period_false hα hα' Real.two_pi_pos.ne' hLP hLD hdeck a₀ ?_
    fun s hs => hinj a₀ s (by rw [hs])
  apply btzDev_injective 0 btzV0_pos
  apply nullToMink.injective
  show btzDevM 0 btzV0 _ = btzDevM 0 btzV0 _
  rw [hLD, hLD]
  exact congrArg _ (massDevM_turn_two_pi _)

theorem isom_smul_eq (g : 𝐆) (v : 𝐗) :
    g • v = (g.1 : 𝐗 ≃ᵃ[ℝ] 𝐗).linear v + g • (0 : 𝐗) := by
  have h := (g.1 : 𝐗 ≃ᵃ[ℝ] 𝐗).toAffineMap.linearMap_vsub v 0
  rw [vsub_eq_sub, vsub_eq_sub, sub_zero] at h
  rw [show (g.1 : 𝐗 ≃ᵃ[ℝ] 𝐗).linear v = g • v - g • (0 : 𝐗) from h]; abel

/-- **Extreme BTZ to massive is impossible**: the turns of the target keep the time `t`; three
points of `𝔼₀` one turn apart have the second difference `8π² r u`, `u` a future light-like vector,
whose image has a positive time. -/
theorem lift_btz_massive_false {k : GammaA α₂}
    (hLD : ∀ a, massDevM (L a) = g • btzDevM 0 btzV0 (e0BoxSec a.1))
    (hdeck : ∀ a : e0Box c t₀ δ, L ⟨turn a.1 (2 * π), turn_mem a.2 _⟩ = k • L a)
    (a₀ : e0Box c t₀ δ) : False := by
  set a₁ : e0Box c t₀ δ := ⟨turn a₀.1 (2 * π), turn_mem a₀.2 _⟩ with ha₁
  set a₂ : e0Box c t₀ δ := ⟨turn a₁.1 (2 * π), turn_mem a₁.2 _⟩ with ha₂
  have ht : ∀ a : e0Box c t₀ δ, (g • btzDevM 0 btzV0 (e0BoxSec (turn a.1 (2 * π)))).1 =
      (g • btzDevM 0 btzV0 (e0BoxSec a.1)).1 := by
    intro a
    rw [← hLD a, ← hLD ⟨turn a.1 (2 * π), turn_mem a.2 _⟩, hdeck]
    rfl
  have h1 := ht a₀
  have h2 := ht a₁
  set A := (g.1 : 𝐗 ≃ᵃ[ℝ] 𝐗).linear with hA
  set r := (e0BoxSec a₀.1).1.r with hr
  have hr0 : 0 < r := e0BoxSec_mem _
  have hdiff : btzDevM 0 btzV0 (e0BoxSec a₂.1) - btzDevM 0 btzV0 (e0BoxSec a₁.1) -
      (btzDevM 0 btzV0 (e0BoxSec a₁.1) - btzDevM 0 btzV0 (e0BoxSec a₀.1)) =
      (8 * π ^ 2 * r) • nullToMink nullU := by
    have hr1 : (e0BoxSec a₁.1).1.r = r := by
      rw [ha₁, e0BoxSec_turn, gammaA_smul_r]
    have hr2 : (e0BoxSec a₂.1).1.r = r := by
      rw [ha₂, e0BoxSec_turn, gammaA_smul_r, hr1]
    have hθ1 : (e0BoxSec a₁.1).1.θ = (e0BoxSec a₀.1).1.θ + 2 * π := e0BoxSec_turn_θ _ _
    have hθ2 : (e0BoxSec a₂.1).1.θ = (e0BoxSec a₀.1).1.θ + 2 * π + 2 * π := by
      rw [ha₂, e0BoxSec_turn_θ, hθ1]
    have hs1 : (e0BoxSec a₁.1).2 = (e0BoxSec a₀.1).2 := by rw [ha₁, e0BoxSec_turn]; rfl
    have hs2 : (e0BoxSec a₂.1).2 = (e0BoxSec a₀.1).2 := by rw [ha₂, e0BoxSec_turn]; exact hs1
    simp only [btzDevM]
    rw [← map_sub, ← map_sub, ← map_sub, ← map_smul]
    congr 1
    rw [btzDev_coords, btzDev_coords, btzDev_coords, hr1, hr2, hθ1, hθ2, hs1, hs2]
    simp only [btzV0, nullU, Prod.mk_sub_mk, Prod.smul_mk, smul_eq_mul, ← hr]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
  have h3 := congrArg (fun v => (A v).1) hdiff
  simp only [map_sub, map_smul, Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at h3
  rw [isom_smul_eq, isom_smul_eq g (btzDevM 0 btzV0 (e0BoxSec a₀.1))] at h1
  rw [isom_smul_eq, isom_smul_eq g (btzDevM 0 btzV0 (e0BoxSec a₁.1))] at h2
  simp only [Prod.fst_add] at h1 h2
  have h4 : 0 < (A (nullToMink nullU)).1 := by
    have hA' : A ∈ Causal.Flat.lorentz 2 := g.2
    refine lt_of_le_of_ne
      (Causal.Flat.lorentz.isFutureCausal_apply hA' isFutureCausal_nullToMink_nullU).1 fun h => ?_
    have hQ := Causal.Flat.lorentz.minkQ_apply hA' (nullToMink nullU)
    rw [minkQ_nullToMink, Causal.Flat.minkQ, ← h] at hQ
    have h2 : (A (nullToMink nullU)).2 = 0 := by simpa [nullQ, nullU] using hQ
    have h3 : A (nullToMink nullU) = 0 := Prod.ext h.symm h2
    rw [LinearEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff] at h3
    simp [nullU] at h3
  have h5 : 0 < 8 * π ^ 2 * r * (A (nullToMink nullU)).1 := by positivity
  have h1' : (A (btzDevM 0 btzV0 (e0BoxSec a₁.1))).1 = (A (btzDevM 0 btzV0 (e0BoxSec a₀.1))).1 :=
    add_right_cancel h1
  have h2' : (A (btzDevM 0 btzV0 (e0BoxSec a₂.1))).1 = (A (btzDevM 0 btzV0 (e0BoxSec a₁.1))).1 :=
    add_right_cancel h2
  linarith

end Lift

/-! ## 3. Morphisms -/

section Morphisms

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 M]
  [SingularGXStructure 𝐆 𝐗 N]

/-- **An `𝕄`-morphism** `f : M → N`, everywhere: continuous, with values in `reg(N)`, and at every
point of `M`, read in the charts, an element of `Isom₀(𝕄)`. So `M` has no singular point; when
`N` has none either, it is a morphism of `𝕄`-manifolds. -/
def IsEMorphism (f : M → N) : Prop := IsRegularOn 𝐆 (aeAtlas 𝐆 𝐗 M) (aeAtlas 𝐆 𝐗 N) f univ

theorem IsEMorphism.isAEMorphism {f : M → N} (hf : IsEMorphism f) : IsAEMorphism 𝐆 𝐗 f :=
  (isAEMorphismOf_iff (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 N).1).2
    ⟨continuousOn_univ.1 hf.continuousOn, univ, isPortly_univ, hf⟩

/-- For `M` without singular point, an `𝕄`-morphism `M → N` is an a.e. `𝕄`-morphism with values in
`reg(N)`. -/
theorem isEMorphism_iff (hM : Reg 𝐆 𝐗 M = univ) {f : M → N} :
    IsEMorphism f ↔ IsAEMorphism 𝐆 𝐗 f ∧ ∀ x, f x ∈ Reg 𝐆 𝐗 N := by
  refine ⟨fun h => ⟨h.isAEMorphism, fun x => h.mapsTo (mem_univ x)⟩, fun ⟨h, hr⟩ => ?_⟩
  have h1 : regLocus 𝐆 𝐗 f = univ := by
    rw [h.regLocus_eq, hM, univ_inter]; exact eq_univ_of_forall hr
  have h2 := isRegularOn_regLocusOf (G := 𝐆) (aeAtlas 𝐆 𝐗 M) (aeAtlas 𝐆 𝐗 N) f
  rwa [show regLocusOf 𝐆 (aeAtlas 𝐆 𝐗 M) (aeAtlas 𝐆 𝐗 N) f = univ from h1] at h2

/-- For `M` without singular point, an `𝕄`-morphism `M → N` is an a.e. `𝕄`-morphism which is a local
homeomorphism. -/
theorem isEMorphism_iff_isLocalHomeomorph (hM : Reg 𝐆 𝐗 M = univ) {f : M → N} :
    IsEMorphism f ↔ IsAEMorphism 𝐆 𝐗 f ∧ IsLocalHomeomorph f := by
  constructor
  · exact fun h => ⟨h.isAEMorphism,
      isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2 h.isLocalHomeomorphOn⟩
  · refine fun ⟨h, hl⟩ => (isEMorphism_iff hM).2 ⟨h, fun x => ?_⟩
    have h1 : x ∈ f ⁻¹' Reg 𝐆 𝐗 N := by rw [(h.preimage_reg_sing hl).1, hM]; trivial
    exact h1

variable {a b : AIdx}

/-- **`reg(𝒰)`**, for `𝒰` an open subset of `𝔼_α`. -/
def regOpens (U : Opens (EAll a)) : Opens (EAll a) :=
  ⟨U ∩ Reg 𝐆 𝐗 (EAll a), U.isOpen.inter (isOpen_reg 𝐆 𝐗 (EAll a))⟩

/-- It is the regular locus of `𝒰`, with its induced structure. -/
theorem coe_regOpens (U : Opens (EAll a)) :
    (regOpens U : Set (EAll a)) = Subtype.val '' Reg 𝐆 𝐗 U := by
  rw [reg_opensSingular]; exact (Subtype.image_preimage_coe _ _).symm

/-- `reg(𝒰)` has no singular point. -/
theorem reg_regOpens (U : Opens (EAll a)) : Reg 𝐆 𝐗 (regOpens U) = univ := by
  rw [reg_opensSingular]; exact eq_univ_of_forall fun x => x.2.2

/-- `reg(𝒰)` is connected if `𝒰` is. -/
theorem isConnected_regOpens {U : Opens (EAll a)} (hU : IsConnected (U : Set (EAll a))) :
    IsConnected (regOpens U : Set (EAll a)) :=
  ⟨(isPortly_reg 𝐆 𝐗 (EAll a)).dense.inter_open_nonempty _ U.isOpen hU.nonempty,
    (isPortly_reg 𝐆 𝐗 (EAll a)).locallyConnectedIn _ U.isOpen hU.isPreconnected⟩

/-- An injective `𝕄`-morphism from an open set `R`, read as a map between the models. -/
theorem extend_facts [Nonempty (EAll b)] {R : Opens (EAll a)} {φ : R → EAll b}
    (hφ : IsEMorphism φ) (hinj : Injective φ) :
    ∃ F : EAll a → EAll b, (∀ x : R, F x = φ x) ∧ (∀ x ∈ R, ContinuousAt F x) ∧
      (∀ x ∈ R, F x ∈ Reg 𝐆 𝐗 (EAll b)) ∧
      (∀ x ∈ R, ∃ c ∈ aeAtlas 𝐆 𝐗 (EAll a), x ∈ c.source ∧ ∃ c' ∈ aeAtlas 𝐆 𝐗 (EAll b),
        F x ∈ c'.source ∧ ∃ h : 𝐆, ∀ᶠ z in 𝓝 x, c' (F z) = h • c z) ∧ InjOn F R := by
  set F : EAll a → EAll b := extend Subtype.val φ fun _ => Classical.arbitrary _ with hF
  have hFφ : ∀ x : R, F x = φ x := fun x => Subtype.val_injective.extend_apply _ _ x
  have hmap : ∀ x : R, map (Subtype.val : R → EAll a) (𝓝 x) = 𝓝 (x : EAll a) := fun x =>
    R.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq x
  refine ⟨F, hFφ, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx y hy h => ?_⟩
  · show Tendsto F (𝓝 x) _
    rw [← hmap ⟨x, hx⟩, tendsto_map'_iff, hFφ ⟨x, hx⟩]
    exact ((continuousOn_univ.1 hφ.continuousOn).tendsto _).congr fun y => (hFφ y).symm
  · rw [hFφ ⟨x, hx⟩]; exact hφ.mapsTo (mem_univ _)
  · obtain ⟨e, he, hxe⟩ := mem_support.1 (hφ.subset_support (mem_univ (⟨x, hx⟩ : R)))
    obtain ⟨c', hc', hxc'⟩ := mem_support.1 (hφ.mapsTo (mem_univ (⟨x, hx⟩ : R)))
    have hv : IsEMorphism (Subtype.val : R → EAll a) := by
      have hR : Reg 𝐆 𝐗 R = univ := eq_univ_of_univ_subset hφ.subset_support
      refine (isEMorphism_iff hR).2 ⟨isAEMorphism_opensSingular_val R, fun y => ?_⟩
      have : y ∈ Reg 𝐆 𝐗 R := by rw [hR]; trivial
      rwa [reg_opensSingular] at this
    obtain ⟨c, hc, hxc⟩ := mem_support.1 (hv.mapsTo (mem_univ (⟨x, hx⟩ : R)))
    obtain ⟨h₁, hh₁⟩ := hv.exists_smul_eq _ (mem_univ _) e he c hc hxe hxc
    obtain ⟨h₂, hh₂⟩ := hφ.exists_smul_eq _ (mem_univ _) e he c' hc' hxe hxc'
    refine ⟨c, hc, hxc, c', hc', by rw [hFφ ⟨x, hx⟩]; exact hxc', h₂ * h₁⁻¹, ?_⟩
    rw [← hmap ⟨x, hx⟩, eventually_map]
    filter_upwards [hh₁, hh₂] with y e1 e2
    rw [hFφ, e2, e1, mul_smul, inv_smul_smul]
  · rw [hFφ ⟨x, hx⟩, hFφ ⟨y, hy⟩] at h
    exact congrArg Subtype.val (hinj h)

end Morphisms

/-! ## 4. The local form near a singular point -/

section Local

/-- The angle of a turn of the cylinder over `𝔼_α`: `α`, and `2π` for `α = 0`. -/
noncomputable def per : AIdx → ℝ
  | none => 2 * π
  | some θ => θ.1

/-- The projection of the cylinder onto `𝔼_α`. -/
noncomputable def mkE : ∀ a : AIdx, DInfty × ℝ → EAll a
  | none => orbitMk (GammaA (2 * π))
  | some θ => eMk θ

/-- The developing map of `𝔼_α` on the cylinder. -/
noncomputable def devE : AIdx → DInfty × ℝ → 𝐗
  | none => btzDevM 0 btzV0
  | some _ => massDevM

theorem mkE_e0BoxSec_mem_reg (a : AIdx) (w : ℂ × ℝ) : mkE a (e0BoxSec w) ∈ Reg 𝐆 𝐗 (EAll a) := by
  rcases a with _ | θ
  · show _ ∈ Reg 𝐆 𝐗 BTZE0
    rw [btzE0_reg_eq]; exact ⟨_, e0BoxSec_mem w, rfl⟩
  · exact mem_reg_of_ne_zero ((eCoord_ne_zero_iff_mem_cylPos θ _).2 ⟨_, e0BoxSec_mem w, rfl⟩)

/-- A singular point has a box of log-polar coordinates in any neighbourhood. -/
theorem exists_box {a : AIdx} (ha : a ≠ twoPi) {U : Set (EAll a)} (hU : IsOpen U) {x₀ : EAll a}
    (hx₀U : x₀ ∈ U) (hx₀ : x₀ ∉ Reg 𝐆 𝐗 (EAll a)) :
    ∃ c t₀ δ : ℝ, 0 < δ ∧ ∀ w ∈ e0Box c t₀ δ, mkE a (e0BoxSec w) ∈ U := by
  rcases a with _ | θ
  · obtain ⟨t₀, ε₁, ε₂, hε₁, hε₂, h⟩ := btzE0_exists_box hx₀ hU hx₀U
    exact ⟨Real.log ε₁, t₀, ε₂, hε₂, fun w hw =>
      h _ ((Real.lt_log_iff_exp_lt hε₁).1 hw.1) hw.2⟩
  · have hθ : θ.1 ≠ 2 * π := fun h => ha (congrArg some (Subtype.ext h))
    obtain ⟨ε, -, δ, hδ, t₀, h, -⟩ := mass_box ⟨θ.1, θ.2, hθ⟩ hU hx₀U hx₀
    exact ⟨_, t₀, δ, hδ, h⟩

/-- **The target `𝔼_{2π} = 𝕄` is impossible.** -/
theorem twoPi_false {a : AIdx} (ha : a ≠ twoPi) {c t₀ δ : ℝ} {F : EAll a → EAll twoPi}
    (hFc : ∀ w ∈ e0Box c t₀ δ, ContinuousAt F (mkE a (e0BoxSec w)))
    (hFloc : ∀ w ∈ e0Box c t₀ δ, ∃ e ∈ aeAtlas 𝐆 𝐗 (EAll a), mkE a (e0BoxSec w) ∈ e.source ∧
      ∃ e' ∈ aeAtlas 𝐆 𝐗 (EAll twoPi), F (mkE a (e0BoxSec w)) ∈ e'.source ∧
      ∃ h : 𝐆, ∀ᶠ z in 𝓝 (mkE a (e0BoxSec w)), e' (F z) = h • e z)
    (hinj : ∀ w ∈ e0Box c t₀ δ, ∀ s, F (mkE a (e0BoxSec (turn w s))) = F (mkE a (e0BoxSec w)) →
      mkE a (e0BoxSec (turn w s)) = mkE a (e0BoxSec w))
    {w₀ : ℂ × ℝ} (hw₀ : w₀ ∈ e0Box c t₀ δ) : False := by
  have hD : IsLocalHomeomorphOn (devE a) (cylPos ℝ) := by
    rcases a with _ | θ
    exacts [isLocalHomeomorphOn_btzDevM 0 btzV0_pos, isLocalHomeomorphOn_massDevM]
  have hmk : Continuous (mkE a) := by
    rcases a with _ | θ <;> exact continuous_quot_mk
  have hchart : ∀ w, ∀ e ∈ aeAtlas 𝐆 𝐗 (EAll a), mkE a (e0BoxSec w) ∈ e.source →
      ∃ g : 𝐆, ∀ᶠ y in 𝓝 (e0BoxSec w), devE a y = g • e (mkE a y) := by
    intro w e he hwe
    rcases a with _ | θ
    · exact btz_eventually_chart btzV0_pos isBTZStructure_btzE0 (e0BoxSec_mem w) he hwe
    · letI : SingularGXStructure 𝐆 𝐗 (Orbits (GammaA θ.1) (DInfty × ℝ)) := eAllStr (some θ)
      exact cyl_eventually_chart (α := θ.1) isLocalHomeomorphOn_massDevM (isMassStructure_eAll θ)
        (e0BoxSec_mem w) he hwe
  obtain ⟨g, hg⟩ := exists_smul_eq_on_of_isLocalHomeomorphOn (G := 𝐆)
    (F := fun w => devTwoPi (F (mkE a (e0BoxSec w)))) (f := devE a ∘ e0BoxSec) isOpen_univ
    (hD.comp isOpenEmbedding_e0BoxSec.isLocalHomeomorph.isLocalHomeomorphOn
      fun w _ => e0BoxSec_mem w) (convex_e0Box c t₀ δ).isPreconnected (subset_univ _) (by
    intro w hw
    obtain ⟨e, he, hwe, e', he', hFe', h, hh⟩ := hFloc w hw
    obtain ⟨g₁, hg₁⟩ := hchart w e he hwe
    obtain ⟨g₂, hg₂⟩ := (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 (EAll twoPi)).1.1.eventually_smul_eq he'
      devTwoPi_mem hFe' (mem_univ _)
    have hσ := isOpenEmbedding_e0BoxSec.continuous.continuousAt (x := w)
    have hσ' : ContinuousAt (fun w => mkE a (e0BoxSec w)) w := (hmk.comp
      isOpenEmbedding_e0BoxSec.continuous).continuousAt
    refine ⟨g₂ * h * g₁⁻¹, ?_⟩
    filter_upwards [hσ.eventually hg₁, hσ'.eventually hh,
      (ContinuousAt.comp (g := F) (f := fun w => mkE a (e0BoxSec w)) (hFc w hw)
        hσ').eventually hg₂] with y e1 e2 e3
    show devTwoPi _ = _ • devE a (e0BoxSec y)
    rw [e1, mul_smul, mul_smul, inv_smul_smul, ← e2]
    exact e3)
  have hF : ∀ s, devE a (e0BoxSec (turn w₀ s)) = devE a (e0BoxSec w₀) ↔
      F (mkE a (e0BoxSec (turn w₀ s))) = F (mkE a (e0BoxSec w₀)) := by
    intro s
    have e1 : devTwoPi (F (mkE a (e0BoxSec (turn w₀ s)))) = g • devE a (e0BoxSec (turn w₀ s)) :=
      hg _ (turn_mem hw₀ s)
    have e2 : devTwoPi (F (mkE a (e0BoxSec w₀))) = g • devE a (e0BoxSec w₀) := hg _ hw₀
    rw [← devTwoPi.injective.eq_iff, e1, e2, (MulAction.injective g).eq_iff]
  rcases a with _ | θ
  · have h1 : mkE none (e0BoxSec (turn w₀ (2 * π))) = mkE none (e0BoxSec w₀) := by
      rw [e0BoxSec_turn]; exact orbitMk_smul _ _
    have h2 := btzDev_injective 0 btzV0_pos (nullToMink.injective ((hF _).2 (congrArg F h1)))
    have h3 := e0BoxSec_turn_θ w₀ (2 * π)
    rw [h2] at h3
    linarith [Real.two_pi_pos]
  · have h1 : mkE (some θ) (e0BoxSec (turn w₀ θ.1)) = mkE (some θ) (e0BoxSec w₀) := by
      rw [e0BoxSec_turn]; exact orbitMk_smul _ _
    obtain ⟨m, hm⟩ := exists_int_of_massDevM_turn ((hF _).2 (congrArg F h1))
    obtain ⟨j, hj⟩ := exists_int_of_orbitMk_turn (α := θ.1)
      (hinj w₀ hw₀ _ ((hF _).1 (massDevM_turn_two_pi w₀)))
    exact ha (congrArg some (Subtype.ext (eq_two_pi_of_ints θ.2 hm hj)))

set_option maxHeartbeats 800000 in
/-- **The local form**: an injective `𝕄`-morphism `F` from the regular part of a neighbourhood of a
singular point of `𝔼_α` into `𝔼_β` has `α = β` and agrees with a rotation-translation on a
non-empty open set. Nothing is asked of `F` at the axis. -/
theorem local_form {a b : AIdx} (ha : a ≠ twoPi) {R : Set (EAll a)}
    {U : Set (EAll a)} (hU : IsOpen U) (hR : R = U ∩ Reg 𝐆 𝐗 (EAll a)) {x₀ : EAll a}
    (hx₀U : x₀ ∈ U) (hx₀ : x₀ ∉ Reg 𝐆 𝐗 (EAll a)) {F : EAll a → EAll b}
    (hFc : ∀ x ∈ R, ContinuousAt F x) (hFreg : ∀ x ∈ R, F x ∈ Reg 𝐆 𝐗 (EAll b))
    (hFloc : ∀ x ∈ R, ∃ c ∈ aeAtlas 𝐆 𝐗 (EAll a), x ∈ c.source ∧ ∃ c' ∈ aeAtlas 𝐆 𝐗 (EAll b),
        F x ∈ c'.source ∧ ∃ h : 𝐆, ∀ᶠ z in 𝓝 x, c' (F z) = h • c z) (hinj : InjOn F R) :
    ∃ h : a = b, ∃ t₀ θ₀ : ℝ, ∃ W : Set (EAll a), IsOpen W ∧ W.Nonempty ∧ W ⊆ R ∧
      ∀ x ∈ W, F x = h ▸ isomE a t₀ θ₀ x := by
  obtain ⟨c, t₀, δ, hδ, hbox⟩ := exists_box ha hU hx₀U hx₀
  have hBR : ∀ w ∈ e0Box c t₀ δ, mkE a (e0BoxSec w) ∈ R := fun w hw => by
    rw [hR]; exact ⟨hbox w hw, mkE_e0BoxSec_mem_reg a w⟩
  set w₀ : ℂ × ℝ := (((c - 1 : ℝ) : ℂ), t₀) with hw₀def
  have hw₀ : w₀ ∈ e0Box c t₀ δ := ⟨by rw [hw₀def, ofReal_re]; linarith, by
    rw [hw₀def, dist_self]; exact hδ⟩
  by_cases hb : b = twoPi
  · subst hb
    exact (twoPi_false ha (fun w hw => hFc _ (hBR w hw)) (fun w hw => hFloc _ (hBR w hw))
      (fun w hw s h => hinj (hBR _ (turn_mem hw s)) (hBR w hw) h) hw₀).elim
  rcases a with _ | θ <;> rcases b with _ | θ'
  · -- `α = β = 0`
    subst hR
    obtain ⟨Ψ, ψ, g, hlift, hpos, hD, W, hWo, hWne, hWU, hWeq⟩ :=
      btzE0_localUnique_core_of_region (isOpen_e0Box c t₀ δ) (convex_e0Box _ _ _) ⟨w₀, hw₀⟩
        (fun w hw s => mem_e0Box_add hw s) (U := U) hbox hFc hFreg hFloc hinj
    have hΨ : Ψ ∈ singularAut 𝐆 𝐗 (EAll none) := btzE0_isAEMorphism_of_lift Ψ ψ g hlift hpos hD
    rw [singularAut_eq ha] at hΨ
    obtain ⟨t₁, θ₁, rfl⟩ := hΨ
    exact ⟨rfl, t₁, θ₁, W, hWo, hWne, hWU, hWeq⟩
  · -- `α = 0`, `β > 0`
    exfalso
    have hθ' : θ'.1 ≠ 2 * π := fun h => hb (congrArg some (Subtype.ext h))
    obtain ⟨L, g, k, -, -, -, hLD, hdeck⟩ := cyl_lift (α₁ := 2 * π) (α₂ := θ'.1) θ'.2.ne'
      (isLocalHomeomorphOn_btzDevM 0 btzV0_pos) isLocalHomeomorphOn_massDevM
      (s₁ := btzE0Structure) (s₂ := eAllStr (some θ')) isBTZStructure_btzE0
      (isMassStructure_eAll θ') (mass_reg ⟨θ'.1, θ'.2, hθ'⟩) (isOpen_e0Box c t₀ δ)
      (convex_e0Box _ _ _) ⟨w₀, hw₀⟩ (fun w hw => mem_e0Box_add hw _) (F := F)
      (fun w hw => hFc _ (hBR w hw)) (fun w hw => hFreg _ (hBR w hw))
      (fun w hw => hFloc _ (hBR w hw))
    exact lift_btz_massive_false hLD hdeck ⟨w₀, hw₀⟩
  · -- `α > 0`, `β = 0`
    exfalso
    have hθ : θ.1 ≠ 2 * π := fun h => ha (congrArg some (Subtype.ext h))
    obtain ⟨L, g, k, -, hLP, hLq, hLD, hdeck⟩ := cyl_lift (α₁ := θ.1) (α₂ := 2 * π)
      btz_two_pi_ne_zero isLocalHomeomorphOn_massDevM (isLocalHomeomorphOn_btzDevM 0 btzV0_pos)
      (s₁ := eAllStr (some θ)) (s₂ := btzE0Structure) (isMassStructure_eAll θ)
      isBTZStructure_btzE0 btzE0_reg_eq (isOpen_e0Box c t₀ δ)
      (convex_e0Box _ _ _) ⟨w₀, hw₀⟩ (fun w hw => mem_e0Box_add hw _) (F := F)
      (fun w hw => hFc _ (hBR w hw)) (fun w hw => hFreg _ (hBR w hw))
      (fun w hw => hFloc _ (hBR w hw))
    refine lift_massive_btz_false θ.2 hθ hLP hLD hdeck (fun a s h => ?_) ⟨w₀, hw₀⟩
    rw [hLq, hLq] at h
    exact exists_int_of_orbitMk_turn (hinj (hBR _ (turn_mem a.2 s)) (hBR _ a.2) h)
  · -- `α > 0`, `β > 0`
    have hθ : θ.1 ≠ 2 * π := fun h => ha (congrArg some (Subtype.ext h))
    have hθ' : θ'.1 ≠ 2 * π := fun h => hb (congrArg some (Subtype.ext h))
    obtain ⟨L, g, k, hLc, hLP, hLq, hLD, hdeck⟩ := cyl_lift (α₁ := θ.1) (α₂ := θ'.1) θ'.2.ne'
      isLocalHomeomorphOn_massDevM isLocalHomeomorphOn_massDevM
      (s₁ := eAllStr (some θ)) (s₂ := eAllStr (some θ')) (isMassStructure_eAll θ)
      (isMassStructure_eAll θ') (mass_reg ⟨θ'.1, θ'.2, hθ'⟩) (isOpen_e0Box c t₀ δ)
      (convex_e0Box _ _ _) ⟨w₀, hw₀⟩ (fun w hw => mem_e0Box_add hw _) (F := F)
      (fun w hw => hFc _ (hBR w hw)) (fun w hw => hFreg _ (hBR w hw))
      (fun w hw => hFloc _ (hBR w hw))
    obtain ⟨hαβ, γ, τ, hL⟩ := lift_massive θ.2 hθ θ'.2 hLc hLP hLD hdeck (fun a s h => by
      rw [hLq, hLq] at h
      exact exists_int_of_orbitMk_turn (hinj (hBR _ (turn_mem a.2 s)) (hBR _ a.2) h)) ⟨w₀, hw₀⟩
    obtain rfl : θ = θ' := Subtype.ext hαβ
    refine ⟨rfl, τ, 2 * π / θ.1 * γ, eMk θ '' (e0BoxSec '' e0Box c t₀ δ),
      isOpenMap_quotient_mk'_mul _ (isOpenEmbedding_e0BoxSec.isOpenMap _ (isOpen_e0Box _ _ _)),
      ⟨_, _, ⟨w₀, hw₀, rfl⟩, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact hBR w hw
    · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      have h1 : F (eMk θ (e0BoxSec w)) = eMk θ (L ⟨w, hw⟩) := (hLq ⟨w, hw⟩).symm
      rw [h1, hL]
      apply (eCoord (some θ)).injective
      show _ = eCoord (some θ) (isomE (some θ) τ (2 * π / θ.1 * γ) (eMk θ (e0BoxSec w)))
      rw [eCoord_isomE, eCoord_eMk, eCoord_eMk, DInfty.cplx_rot]

end Local

/-! ## 5. `btzprop:isom_strong` -/

section Main

/-- `btzprop:isom_strong`, on the indices of the models. -/
theorem isom_strong_index {a b : AIdx} (ha : a ≠ twoPi) (U : Opens (EAll a))
    (hUc : IsConnected (U : Set (EAll a))) (hU : ∃ x ∈ U, x ∉ Reg 𝐆 𝐗 (EAll a))
    (φ : regOpens U → EAll b) (hφ : IsEMorphism φ) (hinj : Injective φ) :
    ∃ h : a = b, ∃ t₀ θ₀ : ℝ, ∀ x : regOpens U, φ x = h ▸ isomE a t₀ θ₀ x := by
  obtain ⟨x₀, hx₀U, hx₀⟩ := hU
  haveI : Nonempty (EAll b) := ⟨φ ⟨_, (isConnected_regOpens hUc).nonempty.choose_spec⟩⟩
  obtain ⟨F, hFφ, hFc, hFreg, hFloc, hFinj⟩ := extend_facts hφ hinj
  obtain ⟨h, t₀, θ₀, W, hWo, ⟨y, hy⟩, hWR, hWeq⟩ := local_form ha U.isOpen
    (R := (regOpens U : Set (EAll a))) rfl hx₀U hx₀ hFc hFreg hFloc hFinj
  subst h
  refine ⟨rfl, t₀, θ₀, ?_⟩
  haveI : ConnectedSpace (regOpens U) := isConnected_iff_connectedSpace.1 (isConnected_regOpens hUc)
  have h2 : IsAEMorphism 𝐆 𝐗 ((isomE a t₀ θ₀ : EAll a → EAll a) ∘
      (Subtype.val : regOpens U → EAll a)) :=
    (isAEMorphism_isomE ha _ _).comp (isAEMorphism_opensSingular_val (regOpens U))
  have heq := IsAEMorphism.eq_of_eqOn hφ.isAEMorphism h2 (W := Subtype.val ⁻¹' W)
    (hWo.preimage continuous_subtype_val) ⟨⟨y, hWR hy⟩, hy⟩
    (fun v hv => (hFφ v).symm.trans (hWeq v hv))
  exact fun v => congrFun heq v

/-- `btzprop:isom_strong` (`BTZ_1.tex:468–475`), for every `α, β ∈ ℝ₊`, `α ≠ 2π`: an injective
`𝕄`-morphism `φ : reg(𝒰) → 𝔼_β`, `𝒰` an open connected subset of `𝔼_α` containing a singular
point, has `α = β` and is the restriction of an element of `isom(𝔼_α)`. -/
theorem btzprop_isom_strong (α β : ℝ≥0) (hα : (α : ℝ) ≠ 2 * π) (U : Opens (EMod α))
    (hUc : IsConnected (U : Set (EMod α))) (hU : ∃ x ∈ U, x ∈ Sing 𝐆 𝐗 (EMod α))
    (φ : regOpens U → EMod β) (hφ : IsEMorphism φ) (hinj : Injective φ) :
    ∃ h : α = β, ∃ t₀ θ₀ : ℝ, ∀ x : regOpens U, φ x = h ▸ isomE (idx α) t₀ θ₀ x := by
  obtain ⟨h, t₀, θ₀, hx⟩ := isom_strong_index (idx_ne_twoPi hα) U hUc hU φ hφ hinj
  obtain rfl := idx_injective h
  exact ⟨rfl, t₀, θ₀, hx⟩

/-- **Instances**: for every `α ≠ 2π`, every open connected `𝒰 ⊆ 𝔼_α` with a singular point and
every `t₀`, `θ₀`, the rotation-translation meets every hypothesis of `btzprop_isom_strong`; and
`𝒰 = 𝔼_α` is such an open set. -/
theorem exists_instance (α : ℝ≥0) (hα : (α : ℝ) ≠ 2 * π) :
    (IsConnected ((⊤ : Opens (EMod α)) : Set (EMod α)) ∧
      ∃ x ∈ (⊤ : Opens (EMod α)), x ∈ Sing 𝐆 𝐗 (EMod α)) ∧
    ∀ (U : Opens (EMod α)) (t₀ θ₀ : ℝ),
      IsEMorphism (fun x : regOpens U => isomE (idx α) t₀ θ₀ x) ∧
      Injective (fun x : regOpens U => isomE (idx α) t₀ θ₀ x) := by
  have ha := idx_ne_twoPi hα
  obtain ⟨x, hx⟩ := exists_mem_sing ha
  refine ⟨⟨by simpa using isConnected_univ, x, trivial, hx⟩, fun U t₀ θ₀ => ⟨?_, fun x y h =>
    Subtype.ext ((isomE (idx α) t₀ θ₀).injective h)⟩⟩
  refine (isEMorphism_iff_isLocalHomeomorph (reg_regOpens U)).2
    ⟨(isAEMorphism_isomE ha t₀ θ₀).comp (isAEMorphism_opensSingular_val (regOpens U)),
      (isomE (idx α) t₀ θ₀).isLocalHomeomorph.comp
        (regOpens U).isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph⟩

end Main

end IsomStrong

end GX
