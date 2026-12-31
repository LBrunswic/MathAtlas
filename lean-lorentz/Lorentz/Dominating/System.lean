import Lorentz.Dominating.Form
import Lorentz.Minkowski

/-!
# The energy current is causal: symmetric systems

Target `T-loc-dominating-energy` (`programme/roadmap.toml`, DEC-386). **No label is marked**: no label of `ETT.tex`. Lecture notes:
`lectures/ett/16-dominating.tex`; their labels are given between brackets.

> Let $u\in\mathrm{Sol}(M)$ be a solution of a symmetric system, and $C$ a closed cone field on $M$ such that $E_{x,u(x)}(w)\in C(x)$ for all $x\in M$ and all
> $w\in W\setminus\{0\}$. The causality of $\Omega\subset C$, for every open cone field $\Omega\subset C$, dominates the system at $u$. (`thm:energy`)

* `Symbol`, `principal`, `systemEquation`: a first order system `S_{x,u}(du) = f(x, u)` on a manifold; `principal_eq_sum`: the principal part is
  `∑ i, S(dxⁱ) ∂_i u` in any basis, so in any chart.
* `contDiffOn_readSymbolIn`: « of class `C¹` in `(x, z)` » does not depend on the chart.
* `SymmetricSystem`, `SymmetricSystem.equation` [`def:energy-current` (1)]; `energyCurrent` [`def:energy-current` (2)], with `apply_energyCurrent` and
  `eq_energyCurrent_iff`: it is the only vector with `σ(E) = ⟨S(σ) w, w⟩` for every `σ`.
* **`SymmetricSystem.dominates`** [`thm:energy`]; `SymmetricSystem.uniqueAcross`, the same at the hypersurfaces.
* `dominates_of_isSymmetrization`: a system which becomes symmetric after a multiplication by forms `b_{x,z}` (the remark after the proof of `thm:energy`).
* **`SymmetricSystem.dominates_of_states`** [`cor:states`]; `dominatesEquation`: with all the states.
* **`SymmetricSystem.energyCurrent_mem_of_isCompl`** [`prop:several`], `energyCurrent_add`, `dominates_of_isCompl`.

## Hypothesis checklist

| the text | here |
|---|---|
| `M` of class `C^∞`, Hausdorff, with a countable basis | ✓ carried (σ-compact) |
| `W ≠ 0`, of finite dimension, with a scalar product | ✓ carried; ⚠ `W ≠ 0` is not used |
| `S_{x,z}(σ)` symmetric, linear in `σ`, `C¹` in `(x, z)` | ✓ carried (`contDiffOn_symbol`: in the chart at each point, so in every chart, `contDiffOn_readSymbolIn`) |
| `f : M × W → W` of class `C¹` | ✓ carried |
| `C` a closed cone field | ✓ carried, with `hreg`: no full fibre. In the text a closed cone is in an open half space |
| `prop:several`: `W₁`, `W₂` orthogonal, of sum `W`, preserved by `S`, not `0` | ✓ carried; ⚠ « not `0` » is not used |
| `cor:states`: `G ⊆ M × W` | ✓ any set |

## SCOPE (disclosed)

* `IsManifold 𝓘(ℝ, E) 1 M` and `IsManifold 𝓘(ℝ, E) ∞ M` are both asked, as in `Causal.Cone.DominatingBridge`: the first is in the type of the cone fields.
* The remark on the convex hull of two cone fields, after `prop:several`, is not a statement here: `dominates_of_isCompl` asks one closed cone field which contains both.
* Instances: `Dominating.Transport`, `Dominating.Examples`, `Dominating.Slab`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace WaveUniqueness Module
open scoped Manifold ContDiff RealInnerProductSpace
open Causal (Equation localEquation mem_localEquation_iff localEquation_isSolution_iff ClosedConeField ConePair IsRegularCone coneAt
  UniqueAcross)

set_option maxSynthPendingDepth 3

noncomputable section

namespace SymmetricHyperbolic

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
  {W : Type w}

/-! ### First order systems -/

section FirstOrder

variable [NormedAddCommGroup W] [NormedSpace ℝ W]

variable (E M W) in
/-- **A principal symbol**: for `x ∈ M`, `z ∈ W` and a covector `σ` at `x`, an endomorphism `S_{x,z}(σ)` of `W`, linear in `σ`. -/
abbrev Symbol := ∀ x : M, W → (TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) →L[ℝ] W →L[ℝ] W

/-- The symbol at a point, for the covectors of the model space. -/
def Symbol.toModel (S : Symbol E M W) (x : M) (z : W) : (E →L[ℝ] ℝ) →L[ℝ] W →L[ℝ] W := S x z

/-- **A symbol read in the chart at `x₀`**: `(q, z) ↦ (σ ↦ S_{x,z}(σ ∘ de))`, where `e` is the chart and `e(x) = q`. -/
def readSymbol (S : Symbol E M W) (x₀ : M) (p : E × W) : (E →L[ℝ] ℝ) →L[ℝ] W →L[ℝ] W :=
  S.toModel ((chartAt E x₀).symm p.1) p.2 ∘L (ContinuousLinearMap.compL ℝ E E ℝ).flip (chartD x₀ p.1)

/-- **A symbol read in any chart `e`.** For the chart at `x₀` it is `readSymbol`. -/
def readSymbolIn (S : Symbol E M W) (e : OpenPartialHomeomorph M E) (p : E × W) : (E →L[ℝ] ℝ) →L[ℝ] W →L[ℝ] W :=
  S.toModel (e.symm p.1) p.2 ∘L (ContinuousLinearMap.compL ℝ E E ℝ).flip (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm p.1))

/-- **The regularity of the symbol does not depend on the chart**: on a manifold of class `C²`, if it is of class `C¹` in the preferred charts, it is so in every chart
of the maximal atlas. The converse is clear, since the preferred charts are such charts. -/
theorem contDiffOn_readSymbolIn [IsManifold 𝓘(ℝ, E) 2 M] {S : Symbol E M W}
    (h : ∀ x₀ : M, ContDiffOn ℝ 1 (readSymbol S x₀) ((chartAt E x₀).target ×ˢ univ)) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M) : ContDiffOn ℝ 1 (readSymbolIn S e) (e.target ×ˢ univ) := by
  rintro ⟨q, z⟩ ⟨hq, -⟩
  refine ContDiffAt.contDiffWithinAt ?_
  obtain ⟨hψ, hθ, hev⟩ := exists_chart_change he hq
  set x₀ := e.symm q
  set c := chartAt E x₀
  have h0 : ContDiffAt ℝ 1 (fun p : E × W ↦ c (e.symm p.1)) (q, z) :=
    ContDiffAt.comp (g := fun q ↦ c (e.symm q)) (f := (Prod.fst : E × W → E)) (q, z) (hψ.of_le one_le_two) contDiffAt_fst
  have h1 : ContDiffAt ℝ 1 (fun p : E × W ↦ readSymbol S x₀ (c (e.symm p.1), p.2)) (q, z) := by
    refine ContDiffAt.comp (g := readSymbol S x₀) (q, z)
      ((h x₀).contDiffAt ((c.open_target.prod isOpen_univ).mem_nhds ⟨mem_chart_target E x₀, trivial⟩)) ?_
    exact h0.prodMk contDiffAt_snd
  have h2 : ContDiffAt ℝ 1 (fun p : E × W ↦ (ContinuousLinearMap.compL ℝ E E ℝ).flip (fderiv ℝ (fun q ↦ e (c.symm q)) (c (e.symm p.1)))) (q, z) :=
    (ContinuousLinearMap.compL ℝ E E ℝ).flip.contDiff.contDiffAt.comp (q, z) (ContDiffAt.comp (q, z) (hθ.fderiv_right (m := 1) (by norm_num)) h0)
  refine (h1.clm_comp h2).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_fst.continuousAt : ContinuousAt (Prod.fst : E × W → E) (q, z)).eventually hev] with p ⟨hx, hD⟩
  ext σ w
  simp only [readSymbolIn, readSymbol, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
  have e2 : S.toModel (c.symm (c (e.symm p.1))) = S.toModel (e.symm p.1) := by rw [hx]
  rw [hD, e2]
  rfl

variable [FiniteDimensional ℝ E]

variable (E) in
/-- A coordinate of the model space, for a fixed basis. -/
def coordForm (i : Fin (finrank ℝ E)) : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ((finBasis ℝ E).coord i)

/-- **The principal part** `S_{x,z}(D) = ∑ i, S_{x,z}(dxⁱ) D(∂_i)` on a linear map `D : T_x M → W`, for instance `D = du`. It is written with a fixed basis of the
model space; it is the same with any basis (`principal_eq_sum`), hence in any chart. -/
def principal (S : Symbol E M W) (x : M) (z : W) (D : E →L[ℝ] W) : W := ∑ i, S.toModel x z (coordForm E i) (D (finBasis ℝ E i))

/-- A linear map read on two bases. -/
theorem principal_eq_sum {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (S : Symbol E M W) (x : M) (z : W) (D : E →L[ℝ] W) :
    principal S x z D = ∑ i, S.toModel x z (LinearMap.toContinuousLinearMap (b.coord i)) (D (b i)) := by
  set c := finBasis ℝ E
  have h1 : ∀ i, coordForm E i = ∑ j, c.repr (b j) i • LinearMap.toContinuousLinearMap (b.coord j) := fun i ↦ by
    ext y
    have h2 := congrArg (fun y ↦ c.coord i y) (b.sum_repr y)
    simp only [map_sum, map_smul, Basis.coord_apply, smul_eq_mul] at h2
    simp only [coordForm, LinearMap.coe_toContinuousLinearMap', Basis.coord_apply, sum_apply, smul_apply, smul_eq_mul]
    rw [← h2]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have h3 : ∀ j, D (b j) = ∑ i, c.repr (b j) i • D (c i) := fun j ↦ by
    conv_lhs => rw [← c.sum_repr (b j)]
    simp only [map_sum, map_smul]
  simp only [principal, h1, h3, map_sum, map_smul, sum_apply, smul_apply]
  exact Finset.sum_comm

/-- **`u` satisfies the system `S_{x,u}(du) = f(x, u)` at `x`**: it is of class `C¹` at `x`, and the equality holds at `x`. -/
def SystemAt (S : Symbol E M W) (f : M → W → W) (u : M → W) (x : M) : Prop :=
  ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, W) 1 u x ∧ principal S x (u x) (dMap u x) = f x (u x)

theorem SystemAt.congr (S : Symbol E M W) (f : M → W → W) (u v : M → W) (x : M) (h : u =ᶠ[𝓝 x] v) (hu : SystemAt S f u x) :
    SystemAt S f v x := by
  have h1 : (dMap u x : E →L[ℝ] W) = dMap v x := h.mfderiv_eq
  exact ⟨hu.1.congr_of_eventuallyEq h.symm, by rw [← h1, ← h.self_of_nhds]; exact hu.2⟩

/-- **The equation of a first order system**, no symmetry being asked. On an open set `U`, the solutions are the maps of class `C¹` such that
`S_{x,u(x)}(du) = f(x, u(x))` at each `x ∈ U`. -/
def systemEquation (S : Symbol E M W) (f : M → W → W) : Equation M W := localEquation (SystemAt S f) (SystemAt.congr S f)

theorem systemEquation_isSolution_iff {S : Symbol E M W} {f : M → W → W} {u : M → W} : (systemEquation S f).IsSolution u ↔
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) 1 u ∧ ∀ x, principal S x (u x) (dMap u x) = f x (u x) :=
  localEquation_isSolution_iff.trans ⟨fun h ↦ ⟨fun x ↦ (h x).1, fun x ↦ (h x).2⟩, fun h x ↦ ⟨h.1 x, h.2 x⟩⟩

/-- The pairing of the principal part, for a form `A` with `σ(A(w, w')) = b(S(σ) w, w')`. -/
theorem traceL_eq_principal {S : Symbol E M W} {x : M} {z : W} {A : W →L[ℝ] W →L[ℝ] E} {b : W →L[ℝ] W →L[ℝ] ℝ}
    (hA : ∀ (σ : E →L[ℝ] ℝ) (w w' : W), σ (A w w') = b (S.toModel x z σ w) w') (D : E →L[ℝ] W) (w' : W) :
    traceL E (A.flip w' ∘L D) = b (principal S x z D) w' := by
  rw [traceL_eq_sum]
  simp only [principal, map_sum, sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hA (coordForm E i) (D (finBasis ℝ E i)) w'

/-- **`T` symmetrizes the system `(S, f)`** with the forms `b_{x,z}` on `W`: its energy form is `σ(A(w, w')) = b(S(σ) w, w')`, and its right side
`w' ↦ b(f, w')`. So `b(S(σ) ·, ·)` is symmetric. Nothing else is asked of `b`. -/
structure IsSymmetrization (T : FormSystem E M W) (b : M → W → W →L[ℝ] W →L[ℝ] ℝ) (S : Symbol E M W) (f : M → W → W) : Prop where
  form : ∀ (x : M) (z : W) (σ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) (w w' : W), σ (T.form x z w w') = b x z (S x z σ w) w'
  source : ∀ (x : M) (z w' : W), T.source x z w' = b x z (f x z) w'

theorem IsSymmetrization.solvesAt {T : FormSystem E M W} {b : M → W → W →L[ℝ] W →L[ℝ] ℝ} {S : Symbol E M W} {f : M → W → W}
    (h : IsSymmetrization T b S f) {u : M → W} {x : M} (hu : SystemAt S f u x) : T.SolvesAt u x :=
  ⟨hu.1, fun w' ↦ by
    rw [h.source, ← hu.2]
    exact traceL_eq_principal (S := S) (x := x) (z := u x) (A := T.formE x (u x)) (b := b x (u x)) (h.form x (u x)) (dMap u x) w'⟩

/-- The solutions of the system are solutions of the symmetrized one. -/
theorem IsSymmetrization.sol_subset {T : FormSystem E M W} {b : M → W → W →L[ℝ] W →L[ℝ] ℝ} {S : Symbol E M W} {f : M → W → W}
    (h : IsSymmetrization T b S f) (U : Opens M) : (systemEquation S f).Sol U ⊆ T.equation.Sol U :=
  fun _ hu p hp ↦ h.solvesAt (hu p hp)

variable [FiniteDimensional ℝ W] [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] {P : ConePair E M}

/-- **`thm:energy` with a symmetrizer**: a system which becomes symmetric after a multiplication. The energy currents are those of the symmetrized
system. -/
theorem dominates_of_isSymmetrization {T : FormSystem E M W} {b : M → W → W →L[ℝ] W →L[ℝ] ℝ} {S : Symbol E M W} {f : M → W → W}
    (h : IsSymmetrization T b S f) (hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x)) {u : M → W} (hu : (systemEquation S f).IsSolution u)
    (hC : ∀ (x : M) (w : W), w ≠ 0 → (⟨x, T.form x (u x) w w⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ P.causal.carrier) :
    P.causality.Dominates (systemEquation S f) u :=
  (FormSystem.dominates hreg (h.sol_subset _ hu) hC).of_sol_subset h.sol_subset

end FirstOrder

/-! ### Symmetric systems -/

variable [NormedAddCommGroup W] [InnerProductSpace ℝ W]

variable (E M W) in
/-- **A symmetric system** (`def:energy-current`): a symbol `S_{x,z}(σ)`, symmetric, of class `C¹` in `(x, z)`, in the charts, and a map `f : M × W → W` of class
`C¹`. -/
structure SymmetricSystem where
  /-- The principal symbol. -/
  symbol : Symbol E M W
  /-- The right side. -/
  source : M → W → W
  isSymmetric : ∀ (x : M) (z : W) (σ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ), (symbol x z σ : W →ₗ[ℝ] W).IsSymmetric
  contDiffOn_symbol : ∀ x₀ : M, ContDiffOn ℝ 1 (readSymbol symbol x₀) ((chartAt E x₀).target ×ˢ univ)
  contMDiff_source : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, W)) 𝓘(ℝ, W) 1 (fun p : M × W ↦ source p.1 p.2)

namespace SymmetricSystem

variable [FiniteDimensional ℝ E] (S : SymmetricSystem E M W)

/-- **The equation of a symmetric system** (`def:energy-current`, (1)). -/
def equation : Equation M W := systemEquation S.symbol S.source

/-- The solutions on `M`: the maps `u : M → W` of class `C¹` with `S_{x,u(x)}(du) = f(x, u(x))`. -/
theorem isSolution_iff {u : M → W} : S.equation.IsSolution u ↔
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) 1 u ∧ ∀ x, principal S.symbol x (u x) (dMap u x) = S.source x (u x) := systemEquation_isSolution_iff

/-- The energy form `(w, w') ↦ ∑ i, ⟨S(dxⁱ) w, w'⟩ ∂_i`, on the model space. -/
def modelForm (A : (E →L[ℝ] ℝ) →L[ℝ] W →L[ℝ] W) : W →L[ℝ] W →L[ℝ] E :=
  ∑ i, ((ContinuousLinearMap.smulRightL ℝ W E).flip (finBasis ℝ E i)) ∘L (Lorentz.innerForm W ∘L A (coordForm E i))

omit S in
theorem apply_modelForm (A : (E →L[ℝ] ℝ) →L[ℝ] W →L[ℝ] W) (σ : E →L[ℝ] ℝ) (w w' : W) : σ (modelForm A w w') = ⟪A σ w, w'⟫ := by
  have h1 : modelForm A w w' = ∑ i, ⟪A (coordForm E i) w, w'⟫ • finBasis ℝ E i := by
    simp only [modelForm, sum_apply]
    rfl
  have h2 : σ = ∑ i, σ (finBasis ℝ E i) • coordForm E i := by
    ext y
    conv_lhs => rw [← (finBasis ℝ E).sum_repr y]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, coordForm, LinearMap.coe_toContinuousLinearMap', Basis.coord_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [h1]
  conv_rhs => rw [h2]
  simp only [map_sum, map_smul, sum_apply, smul_apply, sum_inner, real_inner_smul_left, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- **The energy current** `E_{x,z}(w)` (`def:energy-current`, (2)): the tangent vector at `x` with `σ(E_{x,z}(w)) = ⟨S_{x,z}(σ) w, w⟩` for every covector `σ`
(`apply_energyCurrent`, `eq_energyCurrent_iff`). -/
def energyCurrent (x : M) (z w : W) : TangentSpace 𝓘(ℝ, E) x := modelForm (E := E) (S.symbol.toModel x z) w w

theorem apply_energyCurrent (x : M) (z w : W) (σ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) :
    σ (S.energyCurrent x z w) = ⟪S.symbol x z σ w, w⟫ := apply_modelForm (S.symbol.toModel x z) σ w w

/-- The energy current is the only vector with this property. -/
theorem eq_energyCurrent_iff (x : M) (z w : W) (y : TangentSpace 𝓘(ℝ, E) x) :
    y = S.energyCurrent x z w ↔ ∀ σ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ, σ y = ⟪S.symbol x z σ w, w⟫ := by
  refine ⟨fun h σ ↦ h ▸ S.apply_energyCurrent x z w σ, fun h ↦ ?_⟩
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ) (V := E)).2 fun σ ↦ ?_
  exact (h σ).trans (S.apply_energyCurrent x z w σ).symm

variable [IsManifold 𝓘(ℝ, E) 1 M]

/-- **The system by its energy form**: `σ(A_{x,z}(w, w')) = ⟨S_{x,z}(σ) w, w'⟩`. -/
def toForm : FormSystem E M W where
  form x z := modelForm (E := E) (S.symbol.toModel x z)
  source x z := Lorentz.innerForm W (S.source x z)
  symm x z w w' := by
    refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ) (V := E)).2 fun σ ↦ ?_
    refine (apply_modelForm (S.symbol.toModel x z) σ w w').trans (.trans ?_ (apply_modelForm (S.symbol.toModel x z) σ w' w).symm)
    exact (S.isSymmetric x z σ w w').trans (real_inner_comm _ _)
  contDiffOn_form x₀ := by
    have h1 : ContDiffOn ℝ 1 (fun p ↦ modelForm (readSymbol S.symbol x₀ p)) ((chartAt E x₀).target ×ˢ univ) := by
      refine ContDiffOn.sum fun i _ ↦ contDiffOn_const.clm_comp (contDiffOn_const.clm_comp ?_)
      exact (S.contDiffOn_symbol x₀).clm_apply contDiffOn_const
    refine h1.congr fun p _ ↦ ?_
    ext w w'
    refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ) (V := E)).2 fun σ ↦ ?_
    rw [apply_modelForm]
    exact apply_modelForm (S.symbol.toModel ((chartAt E x₀).symm p.1) p.2) (σ ∘L chartD x₀ p.1) w w'
  lipschitz_source x₀ z₀ := by
    have hx := mem_chart_target E x₀
    have hx' : (chartAt E x₀).symm (chartAt E x₀ x₀) = x₀ := (chartAt E x₀).left_inv (mem_chart_source E x₀)
    have h1 : ContDiffAt ℝ 1 (fun p : E × W ↦ S.source ((chartAt E x₀).symm p.1) p.2) (chartAt E x₀ x₀, z₀) := by
      have h2 : ContMDiffAt 𝓘(ℝ, E × W) (𝓘(ℝ, E).prod 𝓘(ℝ, W)) 1 (fun p : E × W ↦ ((chartAt E x₀).symm p.1, p.2)) (chartAt E x₀ x₀, z₀) :=
        ((Causal.contMDiffAt_chart_symm hx).comp (chartAt E x₀ x₀, z₀) (contMDiffAt_iff_contDiffAt.2 contDiffAt_fst)).prodMk
          (contMDiffAt_iff_contDiffAt.2 contDiffAt_snd)
      exact contMDiffAt_iff_contDiffAt.1 ((S.contMDiff_source _).comp (chartAt E x₀ x₀, z₀) h2)
    obtain ⟨K, N, hN, hK⟩ := h1.exists_lipschitzOnWith
    obtain ⟨Q, hQ, Z, hZ, hQZ⟩ := mem_nhds_prod_iff.1 hN
    refine ⟨‖Lorentz.innerForm W‖₊ * K, Z, hZ, ?_⟩
    filter_upwards [(chartAt E x₀).continuousAt (mem_chart_source E x₀) hQ, (chartAt E x₀).open_source.mem_nhds (mem_chart_source E x₀)]
      with x hxQ hxs
    refine (Lorentz.innerForm W).lipschitz.comp_lipschitzOnWith (LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_)
    have h3 := hK.dist_le_mul (chartAt E x₀ x, a) (hQZ ⟨hxQ, ha⟩) (chartAt E x₀ x, b) (hQZ ⟨hxQ, hb⟩)
    simpa [Prod.dist_eq, (chartAt E x₀).left_inv hxs] using h3

theorem isSymmetrization_toForm : IsSymmetrization S.toForm (fun _ _ ↦ Lorentz.innerForm W) S.symbol S.source where
  form x z σ w w' := apply_modelForm (S.symbol.toModel x z) σ w w'
  source _ _ _ := rfl

/-- The two descriptions have the same solutions. -/
theorem toForm_solvesAt_iff {u : M → W} {x : M} : S.toForm.SolvesAt u x ↔ SystemAt S.symbol S.source u x := by
  refine ⟨fun h ↦ ⟨h.1, ext_inner_right ℝ fun w' ↦ ?_⟩, S.isSymmetrization_toForm.solvesAt⟩
  exact (traceL_eq_principal (S := S.symbol) (x := x) (z := u x) (A := S.toForm.formE x (u x)) (b := Lorentz.innerForm W)
    (S.isSymmetrization_toForm.form x (u x)) (dMap u x) w').symm.trans (h.2 w')

/-! ### The energy current is causal -/

variable [FiniteDimensional ℝ W] {S} {u : M → W}

/-- **The energy current is causal, at the hypersurfaces**: if the closed cone field `C` contains the energy currents of the solution `u`, then `u` is
unique across the hypersurfaces of `C`. -/
theorem uniqueAcross {C : ClosedConeField E M} (hu : S.equation.IsSolution u)
    (hC : ∀ (x : M) (w : W), w ≠ 0 → (⟨x, S.energyCurrent x (u x) w⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ C.carrier) :
    UniqueAcross C S.equation u := by
  have h := FormSystem.uniqueAcross (S := S.toForm) (S.isSymmetrization_toForm.sol_subset _ hu) hC
  exact ⟨fun V p hp v hv ↦ h.1 V p hp v (S.isSymmetrization_toForm.sol_subset _ hv),
    fun V p hp v hv ↦ h.2 V p hp v (S.isSymmetrization_toForm.sol_subset _ hv)⟩

variable [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] {P : ConePair E M}

/-- **The energy current is causal** (`thm:energy`). Let `u` be a solution of a symmetric system on `M`, and `C` a closed cone field on `M`, with no full fibre, such
that `E_{x,u(x)}(w) ∈ C(x)` for all `x ∈ M` and `w ≠ 0`. The causality of `Ω ⊆ C`, for every open cone field `Ω ⊆ C`, dominates the system at `u`. Here `C` and `Ω` are
the two fields of `P`. The coefficients may depend on the solution: only the cones of `u` count. -/
theorem dominates (hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x)) (hu : S.equation.IsSolution u)
    (hC : ∀ (x : M) (w : W), w ≠ 0 → (⟨x, S.energyCurrent x (u x) w⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ P.causal.carrier) :
    P.causality.Dominates S.equation u :=
  (uniqueAcross hu hC).dominates hreg

/-- **A set of states** (`cor:states`): `G ⊆ M × W`, and `C` contains the energy currents `E_{x,z}(w)` for `(x, z) ∈ G`, `w ≠ 0`. The causality of `C` dominates the
system at every solution with its values in `G`. -/
theorem dominates_of_states (hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x)) {G : Set (M × W)}
    (hG : ∀ (x : M) (z w : W), (x, z) ∈ G → w ≠ 0 → (⟨x, S.energyCurrent x z w⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ P.causal.carrier)
    (hu : S.equation.IsSolution u) (huG : ∀ x, (x, u x) ∈ G) : P.causality.Dominates S.equation u :=
  dominates hreg hu fun x w hw ↦ hG x (u x) w (huG x) hw

/-- With every state: the causality dominates the system, at all its solutions. -/
theorem dominatesEquation (hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x))
    (hC : ∀ (x : M) (z w : W), w ≠ 0 → (⟨x, S.energyCurrent x z w⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ P.causal.carrier) :
    P.causality.DominatesEquation S.equation := fun _ hu ↦ dominates hreg hu fun x w hw ↦ hC x _ w hw

/-! ### Several unknowns -/

section Several

omit [FiniteDimensional ℝ W] [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **The energy current of an orthogonal sum is the sum**: `E(w₁ + w₂) = E(w₁) + E(w₂)`, if `S(σ)` preserves two orthogonal subspaces. -/
theorem energyCurrent_add {W₁ W₂ : Submodule ℝ W} (horth : W₁ ⟂ W₂) {x : M} {z : W}
    (h₁ : ∀ (σ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ), ∀ w ∈ W₁, S.symbol x z σ w ∈ W₁)
    (h₂ : ∀ (σ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ), ∀ w ∈ W₂, S.symbol x z σ w ∈ W₂) {w₁ w₂ : W} (hw₁ : w₁ ∈ W₁) (hw₂ : w₂ ∈ W₂) :
    S.energyCurrent x z (w₁ + w₂) = S.energyCurrent x z w₁ + S.energyCurrent x z w₂ := by
  refine ((S.eq_energyCurrent_iff x z (w₁ + w₂) _).2 fun σ ↦ ?_).symm
  have e1 : ⟪S.symbol x z σ w₁, w₂⟫ = 0 := Submodule.isOrtho_iff_inner_eq.1 horth _ (h₁ σ w₁ hw₁) _ hw₂
  have e2 : ⟪S.symbol x z σ w₂, w₁⟫ = 0 := Submodule.isOrtho_iff_inner_eq.1 horth.symm _ (h₂ σ w₂ hw₂) _ hw₁
  rw [map_add, apply_energyCurrent, apply_energyCurrent, map_add, inner_add_left, inner_add_right, inner_add_right, e1, e2]
  ring

/-- **Several unknowns** (`prop:several`): `W = W₁ ⊕ W₂`, orthogonal, preserved by `S`. If the closed cone field `C` contains the energy currents of `u` for the
`w ≠ 0` of `W₁` and of `W₂`, it contains them for all the `w ≠ 0`. That `W₁` and `W₂` are not `0` is not used. -/
theorem energyCurrent_mem_of_isCompl [IsManifold 𝓘(ℝ, E) 1 M] {C : ClosedConeField E M} {W₁ W₂ : Submodule ℝ W} (horth : W₁ ⟂ W₂)
    (hsup : W₁ ⊔ W₂ = ⊤)
    (h₁ : ∀ (x : M) (z : W) (σ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ), ∀ w ∈ W₁, S.symbol x z σ w ∈ W₁)
    (h₂ : ∀ (x : M) (z : W) (σ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ), ∀ w ∈ W₂, S.symbol x z σ w ∈ W₂)
    (hC₁ : ∀ (x : M), ∀ w ∈ W₁, w ≠ 0 → (⟨x, S.energyCurrent x (u x) w⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ C.carrier)
    (hC₂ : ∀ (x : M), ∀ w ∈ W₂, w ≠ 0 → (⟨x, S.energyCurrent x (u x) w⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ C.carrier)
    (x : M) (w : W) (hw : w ≠ 0) : (⟨x, S.energyCurrent x (u x) w⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ C.carrier := by
  obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top : w ∈ W₁ ⊔ W₂)
  by_cases h0 : w₁ = 0
  · subst h0
    rw [zero_add] at hw ⊢
    exact hC₂ x w₂ hw₂ hw
  by_cases h0' : w₂ = 0
  · subst h0'
    rw [add_zero]
    exact hC₁ x w₁ hw₁ h0
  rw [energyCurrent_add horth (h₁ x (u x)) (h₂ x (u x)) hw₁ hw₂]
  exact (C.isCone x).add (hC₁ x w₁ hw₁ h0) (hC₂ x w₂ hw₂ h0')

end Several

/-- **So the causality of a closed cone field which contains the energy currents of the two blocks dominates the whole system**, at `u`: the two fields may act on
each other by the terms without derivative, and by the coefficients. -/
theorem dominates_of_isCompl (hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x)) (hu : S.equation.IsSolution u) {W₁ W₂ : Submodule ℝ W}
    (horth : W₁ ⟂ W₂) (hsup : W₁ ⊔ W₂ = ⊤)
    (h₁ : ∀ (x : M) (z : W) (σ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ), ∀ w ∈ W₁, S.symbol x z σ w ∈ W₁)
    (h₂ : ∀ (x : M) (z : W) (σ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ), ∀ w ∈ W₂, S.symbol x z σ w ∈ W₂)
    (hC₁ : ∀ (x : M), ∀ w ∈ W₁, w ≠ 0 → (⟨x, S.energyCurrent x (u x) w⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ P.causal.carrier)
    (hC₂ : ∀ (x : M), ∀ w ∈ W₂, w ≠ 0 → (⟨x, S.energyCurrent x (u x) w⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ P.causal.carrier) :
    P.causality.Dominates S.equation u :=
  dominates hreg hu (energyCurrent_mem_of_isCompl horth hsup h₁ h₂ hC₁ hC₂)

end SymmetricSystem

end SymmetricHyperbolic
