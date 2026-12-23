import Lorentz.Ricci.Curvature

/-!
# The covariant derivative of the curvature, the second Bianchi identity, the pair symmetry

Target T-lor-second-bianchi (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`). No label is marked.

`Γ : E → E →L[ℝ] E →L[ℝ] E` is a Christoffel map on a normed space, `∇_u X = DX(u) + Γ(u, X)`; the conventions for the curvature are those of
`Ricci/Curvature`. The derivative is the **first** argument: `covCurvature Γ y u a b c` is `(∇_u R)(a, b)c`.

* `covDerivEnd Γ T`: the covariant derivative of a field `T(a, b)c` with values in the space. `covDeriv_end_apply`: it is the one of the
  Leibniz rule. `covCurvature Γ = covDerivEnd Γ (curvature Γ)`. No covariant derivative of `u` enters: `∇T` is linear in `u`.
* `covCurvature_second_bianchi`: **`(∇_a R)(b, c) + (∇_b R)(c, a) + (∇_c R)(a, b) = 0`** for any symmetric `Γ` of class C²;
  `christoffel_second_bianchi`: for a metric of class C³.
* `curvature_pair_symm`: **`B(R(a, b)c, d) = B(R(c, d)a, b)`**, by algebra (`pair_symm_of_symmetries`) from the three symmetries.
* `covCurvature_antisymm`, `covCurvature_first_bianchi`, `covCurvature_skew`, `covCurvature_pair_symm`: `∇_u R` has the symmetries of `R`.
* `covDeriv_intertwine`: covariant derivatives correspond under a field of linear maps that intertwines the connections. The change of frame
  (`SecondBianchi/Frame`) and the change of chart (`SecondBianchi/Manifold`) are instances.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| metric of class C³, `Γ` of class C² | carried, at the point only; ⚠ weakened to C² for `curvature_pair_symm` |
| `Γ` symmetric | ⚠ weakened: at the point only, for `covCurvature_second_bianchi`; near it for the first Bianchi identity of `∇R` |
| `E` finite-dimensional | ⚠ weakened: not used; `E` complete where the regularity of `Γ` is deduced from that of `B` |
| Lorentzian signature | ⚠ weakened: not used, `B` is symmetric and nondegenerate |

## SCOPE (disclosed)

* Where `R` is not differentiable `covCurvature` is a junk value.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter ContinuousLinearMap
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ### The covariant derivative of an `End`-valued 2-form -/

/-- **The action of an endomorphism `L` on a tensor** `T(a, b)c` with values in the space:
`L (T(a, b)c) - T(L a, b)c - T(a, L b)c - T(a, b)(L c)`. It is linear in `L`. -/
def connAct (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] E) : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E :=
  ((compL ℝ E (E →L[ℝ] E →L[ℝ] E) (E →L[ℝ] E →L[ℝ] E)).flip T) ∘L
      (compL ℝ E (E →L[ℝ] E) (E →L[ℝ] E)) ∘L (compL ℝ E E E) -
    compL ℝ E E (E →L[ℝ] E →L[ℝ] E) T -
    ((compL ℝ E (E →L[ℝ] E →L[ℝ] E) (E →L[ℝ] E →L[ℝ] E)).flip T) ∘L (compL ℝ E E (E →L[ℝ] E)).flip -
    ((compL ℝ E (E →L[ℝ] E →L[ℝ] E) (E →L[ℝ] E →L[ℝ] E)).flip T) ∘L
      (compL ℝ E (E →L[ℝ] E) (E →L[ℝ] E)) ∘L (compL ℝ E E E).flip

theorem connAct_apply (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] E) (L : E →L[ℝ] E) (a b c : E) :
    connAct T L a b c = L (T a b c) - T (L a) b c - T a (L b) c - T a b (L c) := rfl

/-- **The covariant derivative** `(∇_u T)(a, b)c` of a field `T` of `End`-valued bilinear maps, for the Christoffel map `Γ`:
`D_u T(a, b)c + Γ(u, T(a, b)c) - T(Γ(u, a), b)c - T(a, Γ(u, b))c - T(a, b)Γ(u, c)`. -/
def covDerivEnd (Γ : E → E →L[ℝ] E →L[ℝ] E) (T : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] E) (y : E) :
    E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E :=
  fderiv ℝ T y + connAct (T y) ∘L Γ y

/-- **The covariant derivative of the curvature**, `(∇_u R)(a, b)c`. -/
def covCurvature (Γ : E → E →L[ℝ] E →L[ℝ] E) (y : E) : E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E :=
  covDerivEnd Γ (curvature Γ) y

variable {Γ : E → E →L[ℝ] E →L[ℝ] E} {T : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] E} {y : E}

theorem covDerivEnd_apply (u a b c : E) : covDerivEnd Γ T y u a b c =
    fderiv ℝ T y u a b c + (Γ y u (T y a b c) - T y (Γ y u a) b c - T y a (Γ y u b) c - T y a b (Γ y u c)) := rfl

theorem covCurvature_apply (u a b c : E) : covCurvature Γ y u a b c =
    fderiv ℝ (curvature Γ) y u a b c + (Γ y u (curvature Γ y a b c) - curvature Γ y (Γ y u a) b c -
      curvature Γ y a (Γ y u b) c - curvature Γ y a b (Γ y u c)) := rfl

theorem covCurvature_congr {Γ₂ : E → E →L[ℝ] E →L[ℝ] E} (h : Γ =ᶠ[𝓝 y] Γ₂) : covCurvature Γ y = covCurvature Γ₂ y := by
  have h1 : curvature Γ =ᶠ[𝓝 y] curvature Γ₂ := h.eventually_nhds.mono fun z hz ↦ curvature_congr hz
  rw [covCurvature, covCurvature, covDerivEnd, covDerivEnd, h1.fderiv_eq, h1.eq_of_nhds, h.eq_of_nhds]

theorem hasFDerivAt_end_apply (hT : DifferentiableAt ℝ T y) (a b c : E) :
    HasFDerivAt (fun z ↦ T z a b c) ((((fderiv ℝ T y).flip a).flip b).flip c) y := by
  have h := ((hT.hasFDerivAt.clm_apply (hasFDerivAt_const a y)).clm_apply (hasFDerivAt_const b y)).clm_apply
    (hasFDerivAt_const c y)
  refine h.congr_fderiv ?_
  ext u
  simp

/-- The derivative of `T` on constant vectors is the derivative of `z ↦ T_z(a, b)c`. -/
theorem fderiv_end_apply (hT : DifferentiableAt ℝ T y) (u a b c : E) :
    fderiv ℝ T y u a b c = fderiv ℝ (fun z ↦ T z a b c) y u := by
  rw [(hasFDerivAt_end_apply hT a b c).fderiv]; rfl

/-- **The Leibniz rule**, which characterizes `∇T`: for differentiable vector fields `X`, `Y`, `Z`,
`∇_u (T(X, Y)Z) = (∇_u T)(X, Y)Z + T(∇_u X, Y)Z + T(X, ∇_u Y)Z + T(X, Y)∇_u Z`. -/
theorem covDeriv_end_apply (hT : DifferentiableAt ℝ T y) {X Y Z : E → E} (hX : DifferentiableAt ℝ X y)
    (hY : DifferentiableAt ℝ Y y) (hZ : DifferentiableAt ℝ Z y) (u : E) :
    covDeriv Γ u (fun z ↦ T z (X z) (Y z) (Z z)) y = covDerivEnd Γ T y u (X y) (Y y) (Z y) +
      T y (covDeriv Γ u X y) (Y y) (Z y) + T y (X y) (covDeriv Γ u Y y) (Z y) + T y (X y) (Y y) (covDeriv Γ u Z y) := by
  have h := ((hT.hasFDerivAt.clm_apply hX.hasFDerivAt).clm_apply hY.hasFDerivAt).clm_apply hZ.hasFDerivAt
  simp only [covDeriv]
  rw [h.fderiv, covDerivEnd_apply]
  simp
  abel

/-! ### Regularity, and the derivative of the curvature -/

theorem contDiffAt_curvature {m n : ℕ∞ω} (hmn : m + 1 ≤ n) (hΓ : ContDiffAt ℝ n Γ y) : ContDiffAt ℝ m (curvature Γ) y := by
  have h0 : ContDiffAt ℝ m Γ y := hΓ.of_le (le_self_add.trans hmn)
  have h1 : ContDiffAt ℝ m (preCurvature Γ) y := by
    have h2 : preCurvature Γ = fun z ↦ fderiv ℝ Γ z +
        ((compL ℝ E (E →L[ℝ] E) (E →L[ℝ] E)).flip (Γ z)) ∘L ((compL ℝ E E E) ∘L Γ z) := by
      funext z; ext u v w; rfl
    rw [h2]
    exact (hΓ.fderiv_right hmn).add ((((compL ℝ E (E →L[ℝ] E) (E →L[ℝ] E)).flip).contDiff.contDiffAt.comp y h0).clm_comp
      (contDiffAt_const.clm_comp h0))
  exact h1.sub ((flipₗᵢ ℝ E E (E →L[ℝ] E)).contDiff.contDiffAt.comp y h1)

theorem fderiv_curvature_apply (hΓ : ContDiffAt ℝ 2 Γ y) (u a b c : E) : fderiv ℝ (curvature Γ) y u a b c =
    fderiv ℝ (fderiv ℝ Γ) y u a b c - fderiv ℝ (fderiv ℝ Γ) y u b a c +
      (fderiv ℝ Γ y u a (Γ y b c) + Γ y a (fderiv ℝ Γ y u b c)) - (fderiv ℝ Γ y u b (Γ y a c) + Γ y b (fderiv ℝ Γ y u a c)) := by
  have hR : DifferentiableAt ℝ (curvature Γ) y := (contDiffAt_curvature (m := 1) (by norm_num) hΓ).differentiableAt one_ne_zero
  have d1 := (hΓ.differentiableAt two_ne_zero).hasFDerivAt
  have d2 := ((hΓ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have ca := hasFDerivAt_const (𝕜 := ℝ) a y
  have cb := hasFDerivAt_const (𝕜 := ℝ) b y
  have cc := hasFDerivAt_const (𝕜 := ℝ) c y
  have h := ((((d2.clm_apply ca).clm_apply cb).clm_apply cc).sub (((d2.clm_apply cb).clm_apply ca).clm_apply cc)).add
    ((d1.clm_apply ca).clm_apply ((d1.clm_apply cb).clm_apply cc)) |>.sub
    ((d1.clm_apply cb).clm_apply ((d1.clm_apply ca).clm_apply cc))
  rw [fderiv_end_apply hR]
  have e : (fun z ↦ curvature Γ z a b c) = fun z ↦
      fderiv ℝ Γ z a b c - fderiv ℝ Γ z b a c + Γ z a (Γ z b c) - Γ z b (Γ z a c) := funext fun z ↦ curvature_apply a b c
  rw [e]
  refine (congrArg (fun L : E →L[ℝ] E ↦ L u) h.fderiv).trans ?_
  simp
  abel

/-! ### The second Bianchi identity -/

/-- **The second Bianchi identity**, for a Christoffel map of class C², symmetric at the point:
`(∇_a R)(b, c) + (∇_b R)(c, a) + (∇_c R)(a, b) = 0`. -/
theorem covCurvature_second_bianchi (hΓ : ContDiffAt ℝ 2 Γ y) (hs : ∀ v w, Γ y v w = Γ y w v) (a b c w : E) :
    covCurvature Γ y a b c w + covCurvature Γ y b c a w + covCurvature Γ y c a b w = 0 := by
  have h2 : ∀ u v, fderiv ℝ (fderiv ℝ Γ) y u v = fderiv ℝ (fderiv ℝ Γ) y v u := hΓ.isSymmSndFDerivAt (by simp)
  have h3 : ∀ u v x, curvature Γ y u v x = -curvature Γ y v u x := fun u v x ↦ curvature_antisymm u v x
  simp only [covCurvature_apply]
  rw [hs b a, hs c a, hs c b, h3 b (Γ y a c), h3 c (Γ y a b), h3 a (Γ y b c)]
  simp only [fderiv_curvature_apply hΓ, curvature_apply, map_add, map_sub]
  rw [h2 b a, h2 c a, h2 c b]
  abel

/-! ### Symmetries that pass to `∇R` -/

theorem covCurvature_antisymm (hΓ : ContDiffAt ℝ 2 Γ y) (u a b c : E) :
    covCurvature Γ y u a b c = -covCurvature Γ y u b a c := by
  have h3 : ∀ u v x, curvature Γ y u v x = -curvature Γ y v u x := fun u v x ↦ curvature_antisymm u v x
  rw [covCurvature_apply, covCurvature_apply, h3 b a c, h3 (Γ y u b), h3 b (Γ y u a), h3 b a,
    fderiv_curvature_apply hΓ, fderiv_curvature_apply hΓ, map_neg]
  abel

/-- **The first Bianchi identity for `∇R`**: `(∇_u R)(a, b)c + (∇_u R)(b, c)a + (∇_u R)(c, a)b = 0`. -/
theorem covCurvature_first_bianchi (hΓ : ContDiffAt ℝ 2 Γ y) (hs : ∀ᶠ z in 𝓝 y, ∀ v w, Γ z v w = Γ z w v) (u a b c : E) :
    covCurvature Γ y u a b c + covCurvature Γ y u b c a + covCurvature Γ y u c a b = 0 := by
  have hR : DifferentiableAt ℝ (curvature Γ) y := (contDiffAt_curvature (m := 1) (by norm_num) hΓ).differentiableAt one_ne_zero
  have h1 : ∀ᶠ z in 𝓝 y, ∀ a b c, curvature Γ z a b c + curvature Γ z b c a + curvature Γ z c a b = 0 := by
    filter_upwards [hΓ.eventually (by simp), hs.eventually_nhds] with z h1 h2 a b c
    exact curvature_bianchi (h1.differentiableAt two_ne_zero) h2 a b c
  have h2 : fderiv ℝ (curvature Γ) y u a b c + fderiv ℝ (curvature Γ) y u b c a + fderiv ℝ (curvature Γ) y u c a b = 0 := by
    have e1 := ((hasFDerivAt_end_apply hR a b c).add (hasFDerivAt_end_apply hR b c a)).add (hasFDerivAt_end_apply hR c a b)
    have e2 := e1.unique ((hasFDerivAt_const (0 : E) y).congr_of_eventuallyEq (h1.mono fun z hz ↦ hz a b c))
    exact congrArg (fun L : E →L[ℝ] E ↦ L u) e2
  have h0 := h1.self_of_nhds
  have k0 : Γ y u (curvature Γ y a b c) + Γ y u (curvature Γ y b c a) + Γ y u (curvature Γ y c a b) = 0 := by
    rw [← map_add, ← map_add, h0, map_zero]
  have k1 := h0 (Γ y u a) b c
  have k2 := h0 a (Γ y u b) c
  have k3 := h0 a b (Γ y u c)
  simp only [covCurvature_apply]
  have := congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· + ·) h2 k0) k1) k2) k3
  simp only [add_zero, sub_zero] at this
  rw [← this]
  abel

section Form

variable {B : E → E →L[ℝ] E →L[ℝ] ℝ}

/-- **The pair symmetry, by algebra**: a tensor `R(a, b)c` antisymmetric in `(a, b)`, with the first Bianchi identity and with
`R(a, b)` skew for the symmetric form `β`, satisfies `β(R(a, b)c, d) = β(R(c, d)a, b)`. -/
theorem pair_symm_of_symmetries {β : E →L[ℝ] E →L[ℝ] ℝ} (hβ : ∀ v w, β v w = β w v) {R : E →L[ℝ] E →L[ℝ] E →L[ℝ] E}
    (h1 : ∀ a b c, R a b c = -R b a c) (h2 : ∀ a b c, R a b c + R b c a + R c a b = 0)
    (h3 : ∀ a b c d, β (R a b c) d + β c (R a b d) = 0) (a b c d : E) : β (R a b c) d = β (R c d a) b := by
  have k1 : ∀ a b c d, β (R a b c) d = -β (R b a c) d := fun a b c d ↦ by rw [h1]; simp
  have k2 : ∀ a b c d, β (R a b c) d + β (R b c a) d + β (R c a b) d = 0 := fun a b c d ↦ by
    have := congrArg (fun v ↦ β v d) (h2 a b c)
    simpa using this
  have k3 : ∀ a b c d, β (R a b c) d = -β (R a b d) c := fun a b c d ↦ by
    have := h3 a b c d
    rw [hβ c] at this
    linarith
  linarith [k2 a b c d, k2 b c d a, k2 c d a b, k2 d a b c, k3 a b c d, k3 b c a d, k3 c a b d, k3 b c d a, k3 c d b a, k3 d b c a,
    k3 c d a b, k3 d a c b, k3 a c d b, k3 d a b c, k3 a b d c, k3 b d a c, k1 a b c d, k1 b c a d, k1 c a b d, k1 c d a b, k1 d b c a,
    k1 a c d b, k1 b d a c, k1 d a b c, k1 b c d a]

/-- What is used of the metric in a chart: `B` is, near `y`, a field of symmetric nondegenerate forms, and it is C³ at `y`; then `Γ` is C²
and symmetric near `y`. -/
theorem christoffel_data [CompleteSpace E] (hB : ContDiffAt ℝ 3 B y) (hs : ∀ᶠ z in 𝓝 y, ∀ v w, B z v w = B z w v)
    (hinv : (B y).IsInvertible) : ContDiffAt ℝ 2 (christoffel B) y ∧ ∀ᶠ z in 𝓝 y, ∀ v w, christoffel B z v w = christoffel B z w v := by
  refine ⟨contDiffAt_christoffel (by norm_num) hB hinv, ?_⟩
  filter_upwards [hB.eventually (by simp), hs.eventually_nhds] with x h1 h2 a b
  exact christoffel_symm (h1.differentiableAt three_ne_zero) h2 a b

/-- **The pair symmetry of the curvature** of a field of symmetric nondegenerate forms: `B(R(a, b)c, d) = B(R(c, d)a, b)`. -/
theorem curvature_pair_symm (hB : ContDiffAt ℝ 2 B y) (hs : ∀ᶠ z in 𝓝 y, ∀ v w, B z v w = B z w v)
    (hinv : ∀ᶠ z in 𝓝 y, (B z).IsInvertible) (hΓ : DifferentiableAt ℝ (christoffel B) y) (a b c d : E) :
    B y (curvature (christoffel B) y a b c) d = B y (curvature (christoffel B) y c d a) b := by
  have hΓs : ∀ᶠ z in 𝓝 y, ∀ v w, christoffel B z v w = christoffel B z w v := by
    filter_upwards [hB.eventually (by simp), hs.eventually_nhds] with x h1 h2 a b
    exact christoffel_symm (h1.differentiableAt two_ne_zero) h2 a b
  exact pair_symm_of_symmetries hs.self_of_nhds curvature_antisymm (curvature_bianchi hΓ hΓs)
    (curvature_skew hB hs hinv hΓ) a b c d

variable [CompleteSpace E]

/-- **The second Bianchi identity for a metric of class C³**, in a chart. -/
theorem christoffel_second_bianchi (hB : ContDiffAt ℝ 3 B y) (hs : ∀ᶠ z in 𝓝 y, ∀ v w, B z v w = B z w v)
    (hinv : (B y).IsInvertible) (a b c w : E) :
    covCurvature (christoffel B) y a b c w + covCurvature (christoffel B) y b c a w + covCurvature (christoffel B) y c a b w = 0 :=
  have h := christoffel_data hB hs hinv
  covCurvature_second_bianchi h.1 h.2.self_of_nhds a b c w

/-- **`(∇_u R)(a, b)` is skew for the metric.** -/
theorem covCurvature_skew (hB : ContDiffAt ℝ 3 B y) (hs : ∀ᶠ z in 𝓝 y, ∀ v w, B z v w = B z w v)
    (hinv : ∀ᶠ z in 𝓝 y, (B z).IsInvertible) (u a b c d : E) :
    B y (covCurvature (christoffel B) y u a b c) d + B y c (covCurvature (christoffel B) y u a b d) = 0 := by
  have hΓ := (christoffel_data hB hs hinv.self_of_nhds).1
  have hR : DifferentiableAt ℝ (curvature (christoffel B)) y :=
    (contDiffAt_curvature (m := 1) (by norm_num) hΓ).differentiableAt one_ne_zero
  have hBd := hB.differentiableAt three_ne_zero
  have h1 : ∀ᶠ z in 𝓝 y, ∀ a b c d,
      B z (curvature (christoffel B) z a b c) d + B z c (curvature (christoffel B) z a b d) = 0 := by
    filter_upwards [hB.eventually (by simp), hs.eventually_nhds, hinv.eventually_nhds, hΓ.eventually (by simp)] with z h1 h2 h3 h4 a b c d
    exact curvature_skew (h1.of_le (by norm_num)) h2 h3 (h4.differentiableAt two_ne_zero) a b c d
  have h0 := h1.self_of_nhds
  have hp := fderiv_eq_christoffel hBd hs hinv.self_of_nhds
  have e1 := ((hBd.hasFDerivAt.clm_apply (hasFDerivAt_end_apply hR a b c)).clm_apply (hasFDerivAt_const d y)).add
    ((hBd.hasFDerivAt.clm_apply (hasFDerivAt_const c y)).clm_apply (hasFDerivAt_end_apply hR a b d))
  have e2 := e1.unique ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq (h1.mono fun z hz ↦ hz a b c d))
  have e3 := congrArg (fun L : E →L[ℝ] ℝ ↦ L u) e2
  simp at e3
  rw [hp, hp] at e3
  simp only [covCurvature_apply, map_add, map_sub, add_apply, sub_apply]
  linarith [h0 (christoffel B y u a) b c d, h0 a (christoffel B y u b) c d, h0 a b (christoffel B y u c) d,
    h0 a b c (christoffel B y u d)]

/-- **The pair symmetry of `∇R`**: `B((∇_u R)(a, b)c, d) = B((∇_u R)(c, d)a, b)`. -/
theorem covCurvature_pair_symm (hB : ContDiffAt ℝ 3 B y) (hs : ∀ᶠ z in 𝓝 y, ∀ v w, B z v w = B z w v)
    (hinv : ∀ᶠ z in 𝓝 y, (B z).IsInvertible) (u a b c d : E) :
    B y (covCurvature (christoffel B) y u a b c) d = B y (covCurvature (christoffel B) y u c d a) b := by
  have h := christoffel_data hB hs hinv.self_of_nhds
  exact pair_symm_of_symmetries hs.self_of_nhds (covCurvature_antisymm h.1 u) (covCurvature_first_bianchi h.1 h.2 u)
    (covCurvature_skew hB hs hinv u) a b c d

end Form

/-! ### Change of frame and change of coordinates -/

/-- **Covariant derivatives correspond under a field `M` of linear maps** that intertwines the tensors, `M(T(a, b)c) = T'(M a, M b)(M c)`, and the
connections, `D_x M v + γ(M v) = M(W v)`. Both the change of frame and the change of chart are instances. -/
theorem covDeriv_intertwine {M : E → F →L[ℝ] G} {T : E → F →L[ℝ] F →L[ℝ] F →L[ℝ] F} {T' : E → G →L[ℝ] G →L[ℝ] G →L[ℝ] G}
    (hM : DifferentiableAt ℝ M y) (hT : DifferentiableAt ℝ T y) (hT' : DifferentiableAt ℝ T' y)
    (h : ∀ᶠ z in 𝓝 y, ∀ a b c, M z (T z a b c) = T' z (M z a) (M z b) (M z c)) {x : E} {W : F →L[ℝ] F} {γ : G →L[ℝ] G}
    (hW : ∀ v, fderiv ℝ M y x v + γ (M y v) = M y (W v)) (a b c : F) :
    M y (fderiv ℝ T y x a b c + connAct (T y) W a b c) =
      fderiv ℝ T' y x (M y a) (M y b) (M y c) + connAct (T' y) γ (M y a) (M y b) (M y c) := by
  have ca := hM.hasFDerivAt.clm_apply (hasFDerivAt_const a y)
  have cb := hM.hasFDerivAt.clm_apply (hasFDerivAt_const b y)
  have cc := hM.hasFDerivAt.clm_apply (hasFDerivAt_const c y)
  have e1 := hM.hasFDerivAt.clm_apply (((hT.hasFDerivAt.clm_apply (hasFDerivAt_const a y)).clm_apply
    (hasFDerivAt_const b y)).clm_apply (hasFDerivAt_const c y))
  have e2 := ((hT'.hasFDerivAt.clm_apply ca).clm_apply cb).clm_apply cc
  have e3 := congrArg (fun L : E →L[ℝ] G ↦ L x) (e1.unique (e2.congr_of_eventuallyEq (h.mono fun z hz ↦ hz a b c)))
  simp at e3
  have h0 := h.self_of_nhds
  have hW' : ∀ v, fderiv ℝ M y x v = M y (W v) - γ (M y v) := fun v ↦ eq_sub_of_add_eq (hW v)
  simp only [hW', h0, map_sub, sub_apply] at e3
  simp only [connAct_apply, map_add, map_sub, h0]
  rw [← sub_eq_zero] at e3 ⊢
  rw [← e3]
  abel

end Lorentz
