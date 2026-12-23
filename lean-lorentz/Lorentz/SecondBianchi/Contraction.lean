import Lorentz.SecondBianchi.Tensor
import Lorentz.Constraints.Calculus

/-!
# The contracted second Bianchi identity

Target T-lor-second-bianchi (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`). No label is marked.

`E` is a finite-dimensional normed space, `B` a field of symmetric nondegenerate forms, the coefficients of a metric in a chart.

* `metricTrace b S = b^{ij} S(e_i, e_j)`, for `S` bilinear with values in a normed space. `metricTrace_eq_sum_basis`: any basis;
  `metricTrace_eq_sum_gram`: with the inverse of the Gram matrix; `metricTrace_eq_split`: `-S(e₀, e₀) + ∑ h^{ik} S(e_i, e_k)`;
  `metricTrace_eq_formTrace`: it extends `formTrace`.
* `covDerivForm_ricciForm`: `(∇_u Ric)(v, w) = tr (x ↦ (∇_u R)(x, v)w)`. The covariant derivative of forms is that of `Constraints/Calculus`.
* `trace_covCurvature`: **`tr (u ↦ (∇_u R)(a, b)c) = (∇_a Ric)(b, c) - (∇_b Ric)(a, c)`** for any symmetric connection, without a metric.
* `divCurvature B y j`: the divergence on the first pair, `c ↦ B^{ik} (∇_{e_i} R)(e_k, j)c`.
  `divCurvature_eq`: **`B((div R)(j)c, d) = (∇_d Ric)(c, j) - (∇_c Ric)(d, j)`**, exact for every metric of class C³.
  `divCurvature_eq_zero`: **it is `0` when `Ric = 0` near the point.**

## Hypothesis checklist

| hypothesis | here |
|---|---|
| metric of class C³ | carried, at the point only |
| `Ric = 0` on the chart | ⚠ weakened: near the point. At the point alone it is not enough: `∇Ric` enters |
| Lorentzian signature | ⚠ weakened: not used |

## SCOPE (disclosed)

* The twice contracted identity, `div Ric = ½ d(scal)`, is not stated.
* Where `b` is degenerate `metricTrace b` is a junk value.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter ContinuousLinearMap
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Z' : Type*} [NormedAddCommGroup Z'] [NormedSpace ℝ Z']
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-! ### The trace of a vector-valued bilinear map for a nondegenerate form -/

/-- **The trace** `b^{ij} S(e_i, e_j)` of a bilinear map `S` with values in `Z`, for the nondegenerate form `b`. It does not depend on the basis:
`metricTrace_eq_sum_basis`, `metricTrace_eq_sum_gram`. -/
def metricTrace (b : E →L[ℝ] E →L[ℝ] ℝ) (S : E →L[ℝ] E →L[ℝ] Z) : Z :=
  ∑ i, S (Module.finBasis ℝ E i) (b.inverse (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i)))

variable {b : E →L[ℝ] E →L[ℝ] ℝ} {ι : Type*} [Fintype ι]

theorem metricTrace_eq_sum_basis (e : Module.Basis ι ℝ E) (b : E →L[ℝ] E →L[ℝ] ℝ) (S : E →L[ℝ] E →L[ℝ] Z) :
    metricTrace b S = ∑ i, S (e i) (b.inverse (LinearMap.toContinuousLinearMap (e.coord i))) := by
  set f := Module.finBasis ℝ E
  have h1 : ∀ i, f i = ∑ j, e.coord j (f i) • e j := fun i ↦ (e.sum_repr (f i)).symm
  have h2 : ∀ j, LinearMap.toContinuousLinearMap (e.coord j) =
      ∑ i, e.coord j (f i) • LinearMap.toContinuousLinearMap (f.coord i) := fun j ↦ by
    ext v
    have h3 : v = ∑ i, f.coord i v • f i := (f.sum_repr v).symm
    conv_lhs => rw [h3]
    simp only [LinearMap.coe_toContinuousLinearMap', map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [metricTrace]
  calc _ = ∑ i, ∑ j, e.coord j (f i) • S (e j) (b.inverse (LinearMap.toContinuousLinearMap (f.coord i))) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_lhs => rw [h1 i]
        simp only [map_sum, map_smul, sum_apply, smul_apply]
        rfl
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [h2 j]
        simp only [map_sum, map_smul]

/-- **The trace in a basis**, with the inverse `h` of the Gram matrix: `b^{ij} S(e_i, e_j) = ∑ i j, h i j S(e_i, e_j)`. -/
theorem metricTrace_eq_sum_gram [DecidableEq ι] (hb : b.IsInvertible) (e : Module.Basis ι ℝ E) {h : ι → ι → ℝ}
    (hh : ∀ i j, ∑ k, h i k * b (e k) (e j) = if i = j then 1 else 0) (S : E →L[ℝ] E →L[ℝ] Z) :
    metricTrace b S = ∑ i, ∑ k, h i k • S (e i) (e k) := by
  rw [metricTrace_eq_sum_basis e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : b.inverse (LinearMap.toContinuousLinearMap (e.coord i)) = ∑ k, h i k • e k := by
    refine hb.injective ?_
    rw [hb.self_apply_inverse]
    refine ContinuousLinearMap.coe_injective (e.ext fun j ↦ ?_)
    simp [hh, Finsupp.single_apply, eq_comm]
  rw [h1]
  simp only [map_sum, map_smul]

/-- **The trace split along a unit timelike vector** `e₀` orthogonal to the `e i`: `-S(e₀, e₀) + ∑ i k, h i k S(e_i, e_k)`, where `h` is the
inverse of the Gram matrix of the `e i`. -/
theorem metricTrace_eq_split [DecidableEq ι] (hb : b.IsInvertible) (hbs : ∀ v w, b v w = b w v) (e : Module.Basis (Option ι) ℝ E)
    (h0 : b (e none) (e none) = -1) (h1 : ∀ i, b (e none) (e (some i)) = 0) {h : ι → ι → ℝ}
    (hh : ∀ i j, ∑ k, h i k * b (e (some k)) (e (some j)) = if i = j then 1 else 0) (S : E →L[ℝ] E →L[ℝ] Z) :
    metricTrace b S = -S (e none) (e none) + ∑ i, ∑ k, h i k • S (e (some i)) (e (some k)) := by
  let g : Option ι → Option ι → ℝ := fun o o' ↦ o.elim (o'.elim (-1) fun _ ↦ 0) fun i ↦ o'.elim 0 (h i)
  rw [metricTrace_eq_sum_gram hb e (h := g) ?_ S]
  · simp [Fintype.sum_option, g]
  · rintro (_ | i) (_ | j)
    · simp [Fintype.sum_option, g, h0]
    · simp [Fintype.sum_option, g, h1]
    · simp [Fintype.sum_option, g, hbs _ (e none), h1]
    · simp [Fintype.sum_option, g, hh]

/-- For a symmetric form and `Z = ℝ` this is `formTrace`. -/
theorem metricTrace_eq_formTrace (hb : b.IsInvertible) (hbs : ∀ v w, b v w = b w v) (T : E →L[ℝ] E →L[ℝ] ℝ) :
    metricTrace b T = formTrace b T := by
  classical
  rw [formTrace, LinearMap.trace_eq_matrix_trace ℝ (Module.finBasis ℝ E), Matrix.trace, metricTrace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, ← raise_spec hb T, hbs, hb.self_apply_inverse]
  rfl

/-- **The trace is natural**: `l'(tr_{b'} S') = l(tr_b S)` when `b'`, `l' ∘ S'` are the pull-backs of `b`, `l ∘ S` by a linear bijection. -/
theorem metricTrace_pullback {A : F →L[ℝ] E} (hA : Function.Bijective A) (hb : b.IsInvertible) {b' : F →L[ℝ] F →L[ℝ] ℝ} (hb' : b'.IsInvertible)
    (hbA : ∀ v w, b' v w = b (A v) (A w)) {S : E →L[ℝ] E →L[ℝ] Z} {S' : F →L[ℝ] F →L[ℝ] Z'} (l : Z →L[ℝ] Y) (l' : Z' →L[ℝ] Y)
    (h : ∀ v w, l' (S' v w) = l (S (A v) (A w))) : l' (metricTrace b' S') = l (metricTrace b S) := by
  let L : F ≃ₗ[ℝ] E := LinearEquiv.ofBijective (A : F →ₗ[ℝ] E) hA
  rw [metricTrace_eq_sum_basis ((Module.finBasis ℝ F).map L) b S, metricTrace, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [h]
  have h1 : A (b'.inverse (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ F).coord i))) =
      b.inverse (LinearMap.toContinuousLinearMap (((Module.finBasis ℝ F).map L).coord i)) := by
    refine hb.injective (ContinuousLinearMap.ext fun w' ↦ ?_)
    obtain ⟨w, rfl⟩ := hA.2 w'
    rw [← hbA, hb'.self_apply_inverse, hb.self_apply_inverse]
    change (Module.finBasis ℝ F).coord i w = (Module.finBasis ℝ F).repr (L.symm (L w)) i
    rw [LinearEquiv.symm_apply_apply]
    rfl
  rw [h1]
  rfl

/-! ### The Ricci tensor as a field of forms, and its covariant derivative -/

/-- The Ricci form of the Christoffel map `Γ` at `y`, as a continuous bilinear form. -/
def ricciForm (Γ : E → E →L[ℝ] E →L[ℝ] E) (y : E) : E →L[ℝ] E →L[ℝ] ℝ := (ricciTrace (curvature Γ y)).toContinuousBilinearMap

variable {Γ : E → E →L[ℝ] E →L[ℝ] E} {y : E}

theorem ricciForm_apply (v w : E) : ricciForm Γ y v w = ricciTrace (curvature Γ y) v w := rfl

/-- The Ricci contraction, linear in the curvature. -/
def ricciTraceL : (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun R ↦ (ricciTrace R).toContinuousBilinearMap
      map_add' := fun R R' ↦ by
        ext v w
        simp only [LinearMap.toContinuousBilinearMap_apply, add_apply, ricciTrace_apply]
        rw [← map_add]; rfl
      map_smul' := fun c R ↦ by
        ext v w
        simp only [LinearMap.toContinuousBilinearMap_apply, smul_apply, ricciTrace_apply, RingHom.id_apply]
        rw [← map_smul]; rfl }

theorem ricciTraceL_apply (R : E →L[ℝ] E →L[ℝ] E →L[ℝ] E) (v w : E) : ricciTraceL R v w = ricciTrace R v w := rfl

omit [FiniteDimensional ℝ E] in
/-- The Ricci contraction commutes with the action of an endomorphism: traces of commutators vanish. -/
theorem ricciTrace_connAct (R : E →L[ℝ] E →L[ℝ] E →L[ℝ] E) (L : E →L[ℝ] E) (v w : E) :
    ricciTrace (connAct R L) v w = -ricciTrace R (L v) w - ricciTrace R v (L w) := by
  have h : ricciEndo (connAct R L) v w = (L : E →ₗ[ℝ] E) * ricciEndo R v w - ricciEndo R v w * (L : E →ₗ[ℝ] E) -
      ricciEndo R (L v) w - ricciEndo R v (L w) := by
    ext u; rfl
  rw [ricciTrace_apply, h, map_sub, map_sub, map_sub, LinearMap.trace_mul_comm, sub_self, ricciTrace_apply, ricciTrace_apply]
  ring

theorem differentiableAt_ricciForm (hR : DifferentiableAt ℝ (curvature Γ) y) : DifferentiableAt ℝ (ricciForm Γ) y :=
  (ricciTraceL (E := E)).differentiableAt.comp y hR

/-- **`∇Ric` is the contraction of `∇R`**: `(∇_u Ric)(v, w) = tr (x ↦ (∇_u R)(x, v)w)`. -/
theorem covDerivForm_ricciForm (hR : DifferentiableAt ℝ (curvature Γ) y) (u v w : E) :
    covDerivForm Γ (ricciForm Γ) y u v w = ricciTrace (covCurvature Γ y u) v w := by
  have h1 : fderiv ℝ (ricciForm Γ) y = ricciTraceL ∘L fderiv ℝ (curvature Γ) y :=
    ((ricciTraceL (E := E)).hasFDerivAt.comp y hR.hasFDerivAt).fderiv
  have h2 : ricciTrace (covCurvature Γ y u) v w = ricciTraceL (fderiv ℝ (curvature Γ) y u + connAct (curvature Γ y) (Γ y u)) v w := rfl
  rw [h2, map_add, add_apply, add_apply, ricciTraceL_apply (connAct _ _), ricciTrace_connAct, covDerivForm_apply, h1]
  simp only [ricciForm_apply, comp_apply]
  ring

/-! ### The contracted identity -/

/-- The endomorphism `u ↦ (∇_u R)(a, b)c`. -/
def covCurvatureEndo (Γ : E → E →L[ℝ] E →L[ℝ] E) (y a b c : E) : E →ₗ[ℝ] E :=
  (((covCurvature Γ y).flip a).flip b).flip c

omit [FiniteDimensional ℝ E] in
@[simp] theorem covCurvatureEndo_apply (a b c u : E) : covCurvatureEndo Γ y a b c u = covCurvature Γ y u a b c := rfl

/-- **The contracted second Bianchi identity, on the upper index**, for a symmetric Christoffel map of class C²; no metric is used:
`tr (u ↦ (∇_u R)(a, b)c) = (∇_a Ric)(b, c) - (∇_b Ric)(a, c)`. -/
theorem trace_covCurvature (hΓ : ContDiffAt ℝ 2 Γ y) (hs : ∀ v w, Γ y v w = Γ y w v) (a b c : E) :
    LinearMap.trace ℝ E (covCurvatureEndo Γ y a b c) =
      covDerivForm Γ (ricciForm Γ) y a b c - covDerivForm Γ (ricciForm Γ) y b a c := by
  have hR : DifferentiableAt ℝ (curvature Γ) y := (contDiffAt_curvature (m := 1) (by norm_num) hΓ).differentiableAt one_ne_zero
  have h : covCurvatureEndo Γ y a b c = ricciEndo (covCurvature Γ y a) b c - ricciEndo (covCurvature Γ y b) a c := by
    ext u
    have h1 := covCurvature_second_bianchi hΓ hs u a b c
    rw [covCurvature_antisymm hΓ a b u] at h1
    simp only [covCurvatureEndo_apply, LinearMap.sub_apply, ricciEndo_apply]
    rw [← sub_eq_zero, ← h1]
    abel
  rw [h, map_sub, covDerivForm_ricciForm hR, covDerivForm_ricciForm hR, ricciTrace_apply, ricciTrace_apply]

/-- `(u, a) ↦ T u a j`. -/
def fixThird (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) (j : E) : E →L[ℝ] E →L[ℝ] E →L[ℝ] E :=
  compL ℝ E (E →L[ℝ] E →L[ℝ] E) (E →L[ℝ] E) (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) j) ∘L T

omit [FiniteDimensional ℝ E] in
@[simp] theorem fixThird_apply (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) (j u a : E) : fixThird T j u a = T u a j := rfl

/-- **The divergence of the Riemann tensor on its first pair**: the endomorphism `c ↦ B^{ik} (∇_{e_i} R)(e_k, j)c`. -/
def divCurvature (B : E → E →L[ℝ] E →L[ℝ] ℝ) (y j : E) : E →L[ℝ] E :=
  metricTrace (B y) (fixThird (covCurvature (christoffel B) y) j)

variable {B : E → E →L[ℝ] E →L[ℝ] ℝ}

/-- **The contracted second Bianchi identity**, exact for every metric of class C³: the divergence of the Riemann tensor on its first pair is
the antisymmetrised `∇Ric`, `B(B^{ik} (∇_{e_i} R)(e_k, j)c, d) = (∇_d Ric)(c, j) - (∇_c Ric)(d, j)`. -/
theorem divCurvature_eq (hB : ContDiffAt ℝ 3 B y) (hs : ∀ᶠ z in 𝓝 y, ∀ v w, B z v w = B z w v)
    (hinv : ∀ᶠ z in 𝓝 y, (B z).IsInvertible) (j c d : E) : B y (divCurvature B y j c) d =
      covDerivForm (christoffel B) (ricciForm (christoffel B)) y d c j -
        covDerivForm (christoffel B) (ricciForm (christoffel B)) y c d j := by
  classical
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hi := hinv.self_of_nhds
  have h := christoffel_data hB hs hi
  rw [← neg_sub, ← trace_covCurvature h.1 h.2.self_of_nhds c d j, LinearMap.trace_eq_matrix_trace ℝ (Module.finBasis ℝ E), Matrix.trace,
    divCurvature, metricTrace, sum_apply, map_sum, sum_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, fixThird_apply, covCurvature_pair_symm hB hs hinv, covCurvatureEndo_apply,
    eq_neg_of_add_eq_zero_left (covCurvature_skew hB hs hinv _ c d _ j), hi.self_apply_inverse]
  rfl

/-- **For a metric Ricci-flat near `y` the divergence of the Riemann tensor vanishes at `y`.** -/
theorem divCurvature_eq_zero (hB : ContDiffAt ℝ 3 B y) (hs : ∀ᶠ z in 𝓝 y, ∀ v w, B z v w = B z w v)
    (hinv : ∀ᶠ z in 𝓝 y, (B z).IsInvertible) (hRic : ∀ᶠ z in 𝓝 y, ricciTrace (curvature (christoffel B) z) = 0) (j : E) :
    divCurvature B y j = 0 := by
  have h0 : ricciForm (christoffel B) =ᶠ[𝓝 y] fun _ ↦ 0 := hRic.mono fun z hz ↦ by
    ext v w; rw [ricciForm_apply, hz]; rfl
  have h1 : ∀ u v w, covDerivForm (christoffel B) (ricciForm (christoffel B)) y u v w = 0 := fun u v w ↦ by
    rw [covDerivForm_congr h0, covDerivForm_apply]; simp
  ext c
  refine hinv.self_of_nhds.injective (ContinuousLinearMap.ext fun d ↦ ?_)
  rw [divCurvature_eq hB hs hinv, h1, h1]
  simp

/-- The trace of `∇R` over the derivative and the upper index vanishes for a connection Ricci-flat near `y`. -/
theorem trace_covCurvature_eq_zero (hΓ : ContDiffAt ℝ 2 Γ y) (hs : ∀ v w, Γ y v w = Γ y w v)
    (hRic : ∀ᶠ z in 𝓝 y, ricciTrace (curvature Γ z) = 0) (a b c : E) : LinearMap.trace ℝ E (covCurvatureEndo Γ y a b c) = 0 := by
  have h0 : ricciForm Γ =ᶠ[𝓝 y] fun _ ↦ 0 := hRic.mono fun z hz ↦ by
    ext v w; rw [ricciForm_apply, hz]; rfl
  rw [trace_covCurvature hΓ hs, covDerivForm_congr h0, covDerivForm_congr h0, covDerivForm_apply, covDerivForm_apply]
  simp

end Lorentz
