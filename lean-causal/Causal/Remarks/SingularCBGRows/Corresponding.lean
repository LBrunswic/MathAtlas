import Causal.Remarks.SingularCBGRows.Setting
import Causal.CauchyEmbeddingOrder

/-!
# The corresponding points of two Cauchy extensions of a singular flat spacetime

**`lem:corresponding_K`** — `ETT.tex:2100`; **`cor:ext_continue`** — `ETT.tex:2144`; **`cor:model_corresponding`** — `ETT.tex:2158`; **`prop:Cauchy_non_max`** — `ETT.tex:2178`, in the form of DEC-153, false as printed;
**`prop:C_connexe`** — `ETT.tex:2240`; **`prop:Cauchy_point_min`** — `ETT.tex:2270`, in the form of DEC-153, true and empty as printed. For every singular flat spacetime, massive and BTZ lines included. Programme target `T-loc-singular-cbg-rows` (layer 3).

> Let $p\in \partial j_1(N)\cap J^+(\Sigma_1)$ and $q\in \partial j_2(N)\cap J^+(\Sigma_2)$. The following are equivalent: (i) $(p,q)\in C$; (ii) $f$ induces a bijection $K^-(p)\cap J^+(\Sigma_1)\rightarrow K^-(q)\cap J^+(\Sigma_2)$. (`ETT.tex:2101–2107`)

> Let $(p,q)\in C$. Then $f$ extends continuously to $p$ by setting $f(p)=q$. (`ETT.tex:2145`)

> A point $p\in \partial j_1(N)$ has at most one corresponding point $q$. Moreover, if $(p,q)\in C$ and $p\in \sing_\alpha(M_1)$, then $q\in \sing_\alpha(M_2)$. (`ETT.tex:2159–2160`)

> If there exists $(p,q)\in C$ with $J_{M_1}(\Sigma_1,p)\setminus\{p\}\subset j_1(N)$, then $N$ is not maximal among the common sub-extensions of $M_1$ and $M_2$. (`ETT.tex:2179–2180`)

> The set $C_1:=\left\{p\in \partial j_1(N) ~|~ \exists q,~(p,q)\in C\right\}$ is open in $\partial j_1(N)$, and $C$ is closed in $\partial j_1(N)\times \partial j_2(N)$. (`ETT.tex:2241–2242`)

> If $C\neq \emptyset$, then there exists $(p',q')\in C$ with $J_{M_1}(\Sigma_1,p')\setminus\{p'\}\subset j_1(N)$. (`ETT.tex:2271–2272`)

The setting is that of `ETT.tex:2004–2014`: `N` any common sub-extension, with `j₁`, `j₂`; `Σ₀` any Cauchy surface of `M₀`, `Σᵢ` its image in `Mᵢ`; `f = j₂ ∘ j₁⁻¹`. **The set `C`.** The printed one, the pairs whose images in the glued space are not separated
(`ETT.tex:2011`), is `Gluing.C j₁ j₂`; it contains the graph pairs `(j₁(x), j₂(x))`. DEC-153 reads `C` as `Gluing.Cdist j₁ j₂`, the pairs with distinct non-separated images: those of `C` with `p ∈ ∂j₁(N)` (`mem_Cdist_iff`), or with `p ∈ ∂j₁(N)` and `q ∈ ∂j₂(N)` (`Cdist_eq_inter`).

| row | result | which `C` |
|---|---|---|
| `lem:corresponding_K` | **`corresponding_K`**, as printed | the same for both: `p` is a boundary point |
| `cor:ext_continue` | **`ext_continue`**, as printed | the printed one, so the other |
| `cor:model_corresponding` | **`model_corresponding`**, as printed | the printed one, so the other |
| `prop:Cauchy_non_max` | **`cauchy_non_max`** | `Cdist` (DEC-153); **false as printed**: `not_cauchy_non_max_printed` |
| `prop:C_connexe` | **`C_connexe`**, as printed; `isClosed_Cdist` | both |
| `prop:Cauchy_point_min` | **`cauchy_point_min`**, with `cauchy_point_min_future` and `cauchy_point_min_symm` | `Cdist` (DEC-153); as printed it is true and says nothing: `cauchy_point_min_printed` |

## Hypothesis checklist

| paper | here |
|---|---|
| « globally hyperbolic singular flat spacetime » `M₀` | ✓ `IsMassSpacetime (Ici 0) C₀` (DEC-25), massive and BTZ lines together; its global hyperbolicity is in the data of an extension |
| « Cauchy extensions » `M₁`, `M₂` | ✓ `CauchyExtension`, as in `theo:CBG`; carriers in one universe (`Setting`, SCOPE) |
| « `𝕄≥0`-morphism » | ✓ an a.e. morphism; over `M₀`, `M₁` or `M₂` it is injective, and near each point an isometry read in the charts (DEC-60, DEC-25) |
| `p ∈ ∂j₁(N) ∩ J⁺(Σ₁)`, `q ∈ ∂j₂(N) ∩ J⁺(Σ₂)` | ✓ in `lem:corresponding_K`; in the other rows no side of `Σ₁` is asked, as printed |
| `sing_α` | ✓ `SFALocal.sing`, for every `α ≥ 0`, the BTZ points at `α = 0`; regular points are in none (DEC-155) |
| `J_{M₁}(Σ₁,p)` | ✓ `J⁺(Σ₁) ∩ J⁻(p)`, as in `ETT.tex:2030` |
| `prop:Cauchy_non_max`: `J_{M₁}(Σ₁,p) ∖ {p} ⊂ j₁(N)` | ⚠ weakened: not asked |

## SCOPE (disclosed)

* `prop:Cauchy_point_min`: at a point `p'` strictly below `Σ₁` the set `J_{M₁}(Σ₁,p')` is empty, so the form of DEC-153 is trivial as soon as `Cdist` has such a pair. The content is in `cauchy_point_min_future` (from a pair above `Σ₁`, a pair above `Σ₁`) and in
  `cauchy_point_min_symm` (both time directions).
* `corresponding_K_causal`: the lemma for the causal morphisms of DEC-17. The other rows are not claimed for them; DEC-60 rules the morphisms of the theorems of § 4.
* The proofs are Sbierski's, not those of the text: for `prop:Cauchy_non_max` and `cor:ext_continue`, the restart (`Causal.Remarks.SingularRestart`); for `prop:Cauchy_point_min`, a spacelike corresponding point.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace SingularRigid SingularGeneral

namespace SingularCBG

universe u

variable {M₀ : Type u} [TopologicalSpace M₀] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₀] {C₀ : Causality M₀} {E₁ E₂ : CauchyExtension.{u, u} C₀}

namespace CommonSubExtension

/-! ### The set `C` -/

/-- **The pairs with distinct non-separated images are those of `C` with `p ∈ ∂j₁(N)`** (DEC-153). -/
theorem mem_Cdist_iff (X : CommonSubExtension E₁ E₂) (h₀ : IsMassSpacetime (Ici 0) C₀) {p : E₁.carrier} {q : E₂.carrier} :
    (p, q) ∈ Gluing.Cdist X.j₁ X.j₂ ↔ p ∈ frontier (range X.j₁) ∧ (p, q) ∈ Gluing.C X.j₁ X.j₂ := by
  haveI := h₀.connected
  exact (X.toSub h₀).mem_Cdist_iff

theorem Cdist_eq_inter (X : CommonSubExtension E₁ E₂) (h₀ : IsMassSpacetime (Ici 0) C₀) :
    Gluing.Cdist X.j₁ X.j₂ = Gluing.C X.j₁ X.j₂ ∩ frontier (range X.j₁) ×ˢ frontier (range X.j₂) := by
  ext ⟨p, q⟩
  constructor
  · intro h
    exact ⟨h.1, Gluing.Cdist_subset_frontier X.isOpenEmbedding₁ X.isOpenEmbedding₂ h⟩
  · rintro ⟨h1, h2, -⟩
    exact (X.mem_Cdist_iff h₀).2 ⟨h2, h1⟩

/-! ### `lem:corresponding_K` -/

/-- **`lem:corresponding_K`** (`ETT.tex:2100`): « Let `p ∈ ∂j₁(N) ∩ J⁺(Σ₁)` and `q ∈ ∂j₂(N) ∩ J⁺(Σ₂)`. The following are equivalent: (i) `(p,q) ∈ C`; (ii) `f` induces a bijection `K⁻(p) ∩ J⁺(Σ₁) → K⁻(q) ∩ J⁺(Σ₂)`. » In (ii), `f` is defined on
`K⁻(p) ∩ J⁺(Σ₁)`: this set is in `j₁(N)`. -/
theorem corresponding_K (X : CommonSubExtension E₁ E₂) (h₀ : IsMassSpacetime (Ici 0) C₀) {S : Set M₀} (hS : C₀.IsCauchySurface S) {p : E₁.carrier} {q : E₂.carrier}
    (hp : p ∈ frontier (range X.j₁) ∩ E₁.causality.Jplus ⊤ (E₁.emb '' S)) (hq : q ∈ frontier (range X.j₂) ∩ E₂.causality.Jplus ⊤ (E₂.emb '' S)) :
    (p, q) ∈ Gluing.C X.j₁ X.j₂ ↔ E₁.causality.Kminus ⊤ {p} ∩ E₁.causality.Jplus ⊤ (E₁.emb '' S) ⊆ range X.j₁ ∧
      BijOn X.f (E₁.causality.Kminus ⊤ {p} ∩ E₁.causality.Jplus ⊤ (E₁.emb '' S)) (E₂.causality.Kminus ⊤ {q} ∩ E₂.causality.Jplus ⊤ (E₂.emb '' S)) := by
  haveI := h₀.connected
  have h := CBG.ett_corresponding_K (𝔊 := SingularRestart.massStr_geometry) (X.toSub h₀) (S := S) (p := p) (q := q) (by rw [← causality_baseStr h₀] at hS; exact hS) hp.1 hq.1
    (by rw [E₁.causality_toDev h₀]; exact hp.2) (by rw [E₂.causality_toDev h₀]; exact hq.2)
  rw [E₁.causality_toDev h₀, E₂.causality_toDev h₀] at h
  exact h

/-! ### `cor:ext_continue`, `cor:model_corresponding` -/

/-- **`cor:ext_continue`** (`ETT.tex:2144`): « Let `(p,q) ∈ C`. Then `f` extends continuously to `p` by setting `f(p) = q`. » -/
theorem ext_continue (X : CommonSubExtension E₁ E₂) (h₀ : IsMassSpacetime (Ici 0) C₀) [DecidableEq E₁.carrier] {p : E₁.carrier} {q : E₂.carrier}
    (hpq : (p, q) ∈ Gluing.C X.j₁ X.j₂) : ContinuousWithinAt (update X.f p q) (insert p (range X.j₁)) p := by
  haveI := h₀.connected
  letI : DecidableEq (E₁.toDev h₀).carrier := ‹DecidableEq E₁.carrier›
  exact CBG.ett_ext_continue (X.toSub h₀) hpq

/-- The germ form: near a boundary point `p` with `(p,q) ∈ C`, `f` is the restriction of a morphism, near each point an isometry read in the charts, which sends `p` to `q`. -/
theorem ext_germ (X : CommonSubExtension E₁ E₂) (h₀ : IsMassSpacetime (Ici 0) C₀) {p : E₁.carrier} {q : E₂.carrier} (hp : p ∈ frontier (range X.j₁))
    (hpq : (p, q) ∈ Gluing.C X.j₁ X.j₂) : ∃ (O : Opens E₁.carrier) (φ : E₁.carrier → E₂.carrier), p ∈ O ∧ IsMorOn (Flat.isom 2) (Minkowski 2) O φ ∧ φ p = q ∧
      EqOn φ X.f ((O : Set E₁.carrier) ∩ range X.j₁) := by
  haveI := h₀.connected
  exact CBG.ett_ext_germ (X.toSub h₀) hp hpq

/-- **`cor:model_corresponding`** (`ETT.tex:2158`): « A point `p ∈ ∂j₁(N)` has at most one corresponding point `q`. Moreover, if `(p,q) ∈ C` and `p ∈ sing_α(M₁)`, then `q ∈ sing_α(M₂)`. » The converse holds too. Regular points are in no
`sing_α` (DEC-155), so `q` is regular if and only if `p` is. -/
theorem model_corresponding (X : CommonSubExtension E₁ E₂) (h₀ : IsMassSpacetime (Ici 0) C₀) :
    (∀ p ∈ frontier (range X.j₁), ∀ q q' : E₂.carrier, (p, q) ∈ Gluing.C X.j₁ X.j₂ → (p, q') ∈ Gluing.C X.j₁ X.j₂ → q = q') ∧
      ∀ (p : E₁.carrier) (q : E₂.carrier), (p, q) ∈ Gluing.C X.j₁ X.j₂ → ∀ α : ℝ, 0 ≤ α →
        (p ∈ SFALocal.sing E₁.carrier α ↔ q ∈ SFALocal.sing E₂.carrier α) := by
  haveI := h₀.connected
  refine ⟨fun p hp ↦ (CBG.ett_model_corresponding (𝔊 := SingularRestart.massStr_geometry) (X.toSub h₀) hp).1, fun p q hpq α hα ↦ ?_⟩
  by_cases hp : p ∈ frontier (range X.j₁)
  · exact (CBG.ett_model_corresponding (𝔊 := SingularRestart.massStr_geometry) (X.toSub h₀) hp).2 q hpq α hα
  · -- a graph pair
    have h1 : (p, q) ∈ Gluing.graph X.j₁ X.j₂ := by
      by_contra h2
      refine hp ((X.mem_Cdist_iff h₀ (q := q)).1 ?_).1
      rw [Gluing.Cdist_eq X.isOpenEmbedding₁ X.isOpenEmbedding₂, ← Gluing.C_eq_closure X.isOpenEmbedding₁ X.isOpenEmbedding₂]
      exact ⟨hpq, h2⟩
    obtain ⟨x, hx⟩ := h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
    have k1 := (isMorOn_top_of_injective X.ext.covered E₁.covered X.isCauchy₁.isAEMorphism X.isCauchy₁.injective).mem_sing_iff (x := x) trivial α
    have k2 := (isMorOn_top_of_injective X.ext.covered E₂.covered X.isCauchy₂.isAEMorphism X.isCauchy₂.injective).mem_sing_iff (x := x) trivial α
    exact k1.symm.trans k2

/-! ### `prop:Cauchy_non_max` -/

/-- **`prop:Cauchy_non_max`, corrected** (`ETT.tex:2178`), `C` read as DEC-153 rules: « If there exists `(p,q) ∈ C` with `J_{M₁}(Σ₁,p) ∖ {p} ⊂ j₁(N)`, then `N` is not maximal among the common sub-extensions of `M₁` and `M₂`. » The hypothesis on
`J_{M₁}(Σ₁,p)` is not needed. -/
theorem cauchy_non_max (X : CommonSubExtension E₁ E₂) (h₀ : IsMassSpacetime (Ici 0) C₀) {p : E₁.carrier} {q : E₂.carrier}
    (hpq : (p, q) ∈ Gluing.Cdist X.j₁ X.j₂) : ¬ X.IsMaximal := by
  haveI := h₀.connected
  exact fun h ↦ CBG.ett_cauchy_non_max (X.toSub h₀) hpq ((isMaximal_toSub_iff h₀).2 h)

/-- Every graph pair is in the printed `C` and satisfies the printed condition. -/
theorem graph_pair (X : CommonSubExtension E₁ E₂) (h₀ : IsMassSpacetime (Ici 0) C₀) {S : Set M₀} (hS : C₀.IsCauchySurface S) (x : X.ext.carrier) :
    (X.j₁ x, X.j₂ x) ∈ Gluing.C X.j₁ X.j₂ ∧ (E₁.causality.Jplus ⊤ (E₁.emb '' S) ∩ E₁.causality.Jminus ⊤ {X.j₁ x}) \ {X.j₁ x} ⊆ range X.j₁ := by
  haveI := h₀.connected
  have h := CBG.ett_cauchy_point_min_literal (X.toSub h₀) (S := S) (by rw [← causality_baseStr h₀] at hS; exact hS) x
  rw [E₁.causality_toDev h₀] at h
  exact h

/-- **`prop:Cauchy_non_max` is false as printed**, for all singular flat spacetimes: any two Cauchy extensions have a maximal common sub-extension, and there is `(p,q) ∈ C`, `C` as printed, with `J_{M₁}(Σ₁,p) ∖ {p} ⊂ j₁(N)`. -/
theorem not_cauchy_non_max_printed (h₀ : IsMassSpacetime (Ici 0) C₀) (E₁ E₂ : CauchyExtension.{u, u} C₀) {S : Set M₀} (hS : C₀.IsCauchySurface S) :
    ∃ X : CommonSubExtension E₁ E₂, X.IsMaximal ∧ ∃ p q, (p, q) ∈ Gluing.C X.j₁ X.j₂ ∧
      (E₁.causality.Jplus ⊤ (E₁.emb '' S) ∩ E₁.causality.Jminus ⊤ {p}) \ {p} ⊆ range X.j₁ := by
  haveI := h₀.connected
  let X := ofSub (CBG.mcghdSubDev (E₁.toDev h₀) (E₂.toDev h₀))
  obtain ⟨x⟩ : Nonempty X.ext.carrier := inferInstance
  exact ⟨X, (isMaximal_toSub_iff h₀).1 CBG.mcghdSubDev_isMaximal, _, _, X.graph_pair h₀ hS x⟩

/-! ### `prop:C_connexe` -/

/-- **`prop:C_connexe`** (`ETT.tex:2240`): « The set `C₁ := {p ∈ ∂j₁(N) | ∃ q, (p,q) ∈ C}` is open in `∂j₁(N)`, and `C` is closed in `∂j₁(N) × ∂j₂(N)`. » `C` as printed; it is closed in `M₁ × M₂`. -/
theorem C_connexe (X : CommonSubExtension E₁ E₂) (h₀ : IsMassSpacetime (Ici 0) C₀) :
    IsOpen {p : frontier (range X.j₁) | ∃ q, ((p : E₁.carrier), q) ∈ Gluing.C X.j₁ X.j₂} ∧
      IsClosed {r : frontier (range X.j₁) × frontier (range X.j₂) | ((r.1 : E₁.carrier), (r.2 : E₂.carrier)) ∈ Gluing.C X.j₁ X.j₂} ∧
      IsClosed (Gluing.C X.j₁ X.j₂) := by
  haveI := h₀.connected
  obtain ⟨W, hWo, hW⟩ : ∃ W : Set E₁.carrier, IsOpen W ∧ {p | p ∈ frontier (range X.j₁) ∧ ∃ q, (p, q) ∈ Gluing.C X.j₁ X.j₂} = W ∩ frontier (range X.j₁) := by
    obtain ⟨⟨W, hW⟩, -⟩ := CBG.ett_C_connexe (X.toSub h₀)
    exact ⟨W.carrier, W.isOpen, hW⟩
  have hC : IsClosed (Gluing.C X.j₁ X.j₂) := by
    rw [Gluing.C_eq_closure X.isOpenEmbedding₁ X.isOpenEmbedding₂]; exact isClosed_closure
  refine ⟨isOpen_induced_iff.2 ⟨W, hWo, ?_⟩, hC.preimage (by fun_prop), hC⟩
  ext p
  have h1 := Set.ext_iff.1 hW p
  constructor
  · intro hp; exact (h1.2 ⟨hp, p.2⟩).2
  · intro hp; exact (h1.1 ⟨p.2, hp⟩).1

/-- The same for `C` as DEC-153 rules: its first projection is the same set, and it is closed in `M₁ × M₂`. -/
theorem isClosed_Cdist (X : CommonSubExtension E₁ E₂) (h₀ : IsMassSpacetime (Ici 0) C₀) : IsClosed (Gluing.Cdist X.j₁ X.j₂) ∧
    ∀ p ∈ frontier (range X.j₁), ∀ q, (p, q) ∈ Gluing.Cdist X.j₁ X.j₂ ↔ (p, q) ∈ Gluing.C X.j₁ X.j₂ :=
  ⟨by rw [X.Cdist_eq_inter h₀]; exact (X.C_connexe h₀).2.2.inter (isClosed_frontier.prod isClosed_frontier),
    fun _ hp _ ↦ (X.mem_Cdist_iff h₀).trans (and_iff_right hp)⟩

/-! ### `prop:Cauchy_point_min` -/

/-- **`prop:Cauchy_point_min`** (`ETT.tex:2270`), `C` read as DEC-153 rules: « If `C ≠ ∅`, then there exists `(p',q') ∈ C` with `J_{M₁}(Σ₁,p') ∖ {p'} ⊂ j₁(N)`. » -/
theorem cauchy_point_min (X : CommonSubExtension E₁ E₂) (h₀ : IsMassSpacetime (Ici 0) C₀) {S : Set M₀} (hS : C₀.IsCauchySurface S)
    (hC : (Gluing.Cdist X.j₁ X.j₂).Nonempty) : ∃ p q, (p, q) ∈ Gluing.Cdist X.j₁ X.j₂ ∧
      (E₁.causality.Jplus ⊤ (E₁.emb '' S) ∩ E₁.causality.Jminus ⊤ {p}) \ {p} ⊆ range X.j₁ := by
  haveI := h₀.connected
  obtain ⟨⟨p, q⟩, h1, h2⟩ := CBG.ett_cauchy_point_min (X.toSub h₀) (S := S) (by rw [← causality_baseStr h₀] at hS; exact hS) hC
  rw [E₁.causality_toDev h₀] at h2
  exact ⟨p, q, h1, h2⟩

/-- The form with both time directions: `p'` is above `Σ₁` with the printed condition, or below it with the reversed one. It says something at a point below `Σ₁`, where the printed condition is empty. -/
theorem cauchy_point_min_symm (X : CommonSubExtension E₁ E₂) (h₀ : IsMassSpacetime (Ici 0) C₀) {S : Set M₀} (hS : C₀.IsCauchySurface S)
    (hC : (Gluing.Cdist X.j₁ X.j₂).Nonempty) : ∃ p q, (p, q) ∈ Gluing.Cdist X.j₁ X.j₂ ∧
      ((p ∈ E₁.causality.Jplus ⊤ (E₁.emb '' S) ∧ (E₁.causality.Jplus ⊤ (E₁.emb '' S) ∩ E₁.causality.Jminus ⊤ {p}) \ {p} ⊆ range X.j₁) ∨
        (p ∈ E₁.causality.Jminus ⊤ (E₁.emb '' S) ∧ (E₁.causality.Jminus ⊤ (E₁.emb '' S) ∩ E₁.causality.Jplus ⊤ {p}) \ {p} ⊆ range X.j₁)) := by
  haveI := h₀.connected
  obtain ⟨⟨p, q⟩, h1, h2⟩ := CBG.ett_cauchy_point_min_symm (X.toSub h₀) (S := S) (by rw [← causality_baseStr h₀] at hS; exact hS) hC
  rw [E₁.causality_toDev h₀] at h2
  exact ⟨p, q, h1, h2⟩

/-- **From a corresponding pair above `Σ₁`, a pair above `Σ₁`** with the printed condition: the content of `prop:Cauchy_point_min`, whose procedure goes down from `p` and stays above `Σ₁` (`ETT.tex:2274`). -/
theorem cauchy_point_min_future (X : CommonSubExtension E₁ E₂) (h₀ : IsMassSpacetime (Ici 0) C₀) {S : Set M₀} (hS : C₀.IsCauchySurface S)
    {p₀ : E₁.carrier} {q₀ : E₂.carrier} (h : (p₀, q₀) ∈ Gluing.Cdist X.j₁ X.j₂) (hp₀ : p₀ ∈ E₁.causality.Jplus ⊤ (E₁.emb '' S)) :
    ∃ p q, (p, q) ∈ Gluing.Cdist X.j₁ X.j₂ ∧ p ∈ E₁.causality.Jplus ⊤ (E₁.emb '' S) ∧
      (E₁.causality.Jplus ⊤ (E₁.emb '' S) ∩ E₁.causality.Jminus ⊤ {p}) \ {p} ⊆ range X.j₁ := by
  haveI := h₀.connected
  let Y := X.toSub h₀
  have hd := Y.cghdData (S := S) (by rw [← causality_baseStr h₀] at hS; exact hS)
  obtain ⟨p, hp, e⟩ := hd.exists_spacelike_corresponding (Y.mem_correspondingSet_of_mem_Cdist h) (by
    show p₀ ∈ (SingularRestart.massStr_geometry.causality (E₁.toDev h₀).str).Jplus ⊤ _
    rw [E₁.causality_toDev h₀]; exact hp₀)
  have kM := CBG.kSide_future _ hd.gh hd.cauchy
  have e2 := (Causality.spacelike_iff hd.causallyConvexIn hd.subset (kM.dense p) kM.separates hp.1).1 e.subset
  have e3 := (e.symm.subset (mem_singleton p)).2
  obtain ⟨q, hq⟩ := Y.mem_Cdist_of_mem_correspondingSet hp
  have hr : (Y.U : Set (E₁.toDev h₀).carrier) = range X.j₁ := Y.coe_U
  change p ∈ (SingularRestart.massStr_geometry.causality (E₁.toDev h₀).str).Jplus ⊤ (E₁.emb '' S) at e3
  change ((SingularRestart.massStr_geometry.causality (E₁.toDev h₀).str).Jplus ⊤ (E₁.emb '' S) ∩ (SingularRestart.massStr_geometry.causality (E₁.toDev h₀).str).Jminus ⊤ {p}) \ {p} ⊆ (Y.U : Set (E₁.toDev h₀).carrier) at e2
  rw [E₁.causality_toDev h₀] at e2 e3
  exact ⟨p, q, hq, e3, hr ▸ e2⟩

/-- **`prop:Cauchy_point_min` as printed is true, and says nothing**: `C` as printed is never empty, and every graph pair satisfies the conclusion. -/
theorem cauchy_point_min_printed (X : CommonSubExtension E₁ E₂) (h₀ : IsMassSpacetime (Ici 0) C₀) {S : Set M₀} (hS : C₀.IsCauchySurface S) :
    (Gluing.C X.j₁ X.j₂).Nonempty ∧ ∃ p q, (p, q) ∈ Gluing.C X.j₁ X.j₂ ∧ (E₁.causality.Jplus ⊤ (E₁.emb '' S) ∩ E₁.causality.Jminus ⊤ {p}) \ {p} ⊆ range X.j₁ := by
  obtain ⟨x⟩ : Nonempty X.ext.carrier := inferInstance
  have h := X.graph_pair h₀ hS x
  exact ⟨⟨_, h.1⟩, _, _, h⟩

end CommonSubExtension

/-! ### `lem:corresponding_K` for the causal morphisms of DEC-17 -/

section Causal

/-- **`lem:corresponding_K` for the causal morphisms** (DEC-17): `M₁`, `M₂` globally hyperbolic singular flat spacetimes, `N` any topological spacetime with Cauchy embeddings `j₁`, `j₂` in the sense of the causalities, `Σ` a Cauchy surface of `N`.
So the truth of the lemma does not depend on OQ-207. -/
theorem corresponding_K_causal {N M₁ M₂ : Type u} [TopologicalSpace N] [Nonempty N] [TopologicalSpace M₁] [TopologicalSpace M₂] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₁]
    [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₂] {D : Causality N} {C₁ : Causality M₁} {C₂ : Causality M₂} (h₁ : IsMassSpacetime (Ici 0) C₁)
    (h₂ : IsMassSpacetime (Ici 0) C₂) {j₁ : N → M₁} {j₂ : N → M₂} (hj₁ : IsCauchyEmbedding D C₁ j₁) (hj₂ : IsCauchyEmbedding D C₂ j₂) {S : Set N}
    (hS : D.IsCauchySurface S) {p : M₁} {q : M₂} (hp : p ∈ frontier (range j₁) ∩ C₁.Jplus ⊤ (j₁ '' S)) (hq : q ∈ frontier (range j₂) ∩ C₂.Jplus ⊤ (j₂ '' S)) :
    (p, q) ∈ Gluing.C j₁ j₂ ↔ C₁.Kminus ⊤ {p} ∩ C₁.Jplus ⊤ (j₁ '' S) ⊆ range j₁ ∧
      BijOn (j₂ ∘ invFun j₁) (C₁.Kminus ⊤ {p} ∩ C₁.Jplus ⊤ (j₁ '' S)) (C₂.Kminus ⊤ {q} ∩ C₂.Jplus ⊤ (j₂ '' S)) := by
  haveI := h₁.t2; haveI := h₁.secondCountable; haveI := h₂.t2; haveI := h₂.secondCountable
  let s₁ : massPreGeometry.{u}.Str M₁ := ⟨inferInstance, massCovered_Ici.1 h₁.covered⟩
  let s₂ : massPreGeometry.{u}.Str M₂ := ⟨inferInstance, massCovered_Ici.1 h₂.covered⟩
  have e₁ : massPreGeometry.causality s₁ = C₁ := h₁.causality_eq.symm
  have e₂ : massPreGeometry.causality s₂ = C₂ := h₂.causality_eq.symm
  have hA₁ := massStr_a2Facts s₁ (by rw [e₁]; exact hj₁.2)
  have hA₂ := massStr_a2Facts s₂ (by rw [e₂]; exact hj₂.2)
  rw [e₁] at hA₁; rw [e₂] at hA₂
  obtain ⟨cv₁, r₁⟩ := IsCauchyEmbedding.rel_iff hj₁ hA₁.causallyArcConnected
  obtain ⟨cv₂, r₂⟩ := IsCauchyEmbedding.rel_iff hj₂ hA₂.causallyArcConnected
  have o₁ := hj₁.isOpenEmbedding
  have o₂ := hj₂.isOpenEmbedding
  have g₁ : ∀ a, invFun j₁ (j₁ a) = a := leftInverse_invFun o₁.injective
  have g₂ : ∀ a, invFun j₂ (j₂ a) = a := leftInverse_invFun o₂.injective
  have hcont : ∀ {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] {k : N → A} {l : N → B}, IsOpenEmbedding k → Continuous l →
      ContinuousOn (l ∘ invFun k) (range k) := by
    intro A B _ _ k l hk hl
    rintro _ ⟨a, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    rw [← hk.continuousAt_iff]
    have : (l ∘ invFun k) ∘ k = l := funext fun x ↦ congrArg l (leftInverse_invFun hk.injective x)
    rw [this]; exact hl.continuousAt
  let U : Opens M₁ := ⟨range j₁, o₁.isOpen_range⟩
  let V : Opens M₂ := ⟨range j₂, o₂.isOpen_range⟩
  have hpair : CBG.IsCorrPair C₁ C₂ U V (j₂ ∘ invFun j₁) (j₁ ∘ invFun j₂) :=
    { mapsTo := by rintro _ ⟨a, rfl⟩; exact ⟨a, by rw [comp_apply, g₁]⟩
      mapsTo_inv := by rintro _ ⟨a, rfl⟩; exact ⟨a, by rw [comp_apply, g₂]⟩
      leftInvOn := by rintro _ ⟨a, rfl⟩; simp only [comp_apply, g₁, g₂]
      rightInvOn := by rintro _ ⟨a, rfl⟩; simp only [comp_apply, g₁, g₂]
      continuousOn := hcont o₁ o₂.continuous
      continuousOn_inv := hcont o₂ o₁.continuous
      le_iff := by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; simp only [comp_apply, g₁]; exact (r₁ a b).1.symm.trans (r₂ a b).1
      lt_iff := by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; simp only [comp_apply, g₁]; exact (r₁ a b).2.symm.trans (r₂ a b).2 }
  have hS₂ : (j₂ ∘ invFun j₁) '' (j₁ '' S) = j₂ '' S := by
    rw [← image_comp]; exact image_congr fun a _ ↦ by simp only [comp_apply, g₁]
  have k := hpair.corresponding_K_bijOn (S := j₁ '' S) (p := p) (q := q) (hA₁.kSide hj₁.2 (hj₁.isCauchySurface_image hS))
    (by rw [hS₂]; exact hA₂.kSide hj₂.2 (hj₂.isCauchySurface_image hS)) cv₁ cv₂ (image_subset_range _ _) hp.1 hq.1 hp.2 (by rw [hS₂]; exact hq.2)
  rw [hS₂] at k
  refine Iff.trans ?_ k
  rw [Gluing.C_eq_closure o₁ o₂]
  constructor
  · intro h O hO O' hO'
    obtain ⟨_, hmem, a, rfl⟩ := mem_closure_iff_nhds.1 h (O ×ˢ O') (prod_mem_nhds hO hO')
    exact ⟨j₁ a, ⟨a, rfl⟩, hmem.1, by simp only [comp_apply, g₁]; exact hmem.2⟩
  · intro h
    refine mem_closure_iff_nhds.2 fun t ht ↦ ?_
    obtain ⟨O, hO, O', hO', hsub⟩ := mem_nhds_prod_iff.1 ht
    obtain ⟨_, ⟨a, rfl⟩, hxO, hfx⟩ := h O hO O' hO'
    simp only [comp_apply, g₁] at hfx
    exact ⟨(j₁ a, j₂ a), hsub ⟨hxO, hfx⟩, a, rfl⟩

end Causal

end SingularCBG

end Causal
