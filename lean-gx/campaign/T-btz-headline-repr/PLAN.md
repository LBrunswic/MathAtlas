# T-btz-headline-repr: the last mathematics of btz, § 4 and § 6

Planner, 2026-12-29. Text: `papers/btz/legacy/labeled/BTZ_1.tex`. Marks: **[q]** quoted, **[l]** strict in the library, **[k]** compiled for
this plan (`PLAN.json`, `compiled_probes`, standard axioms), **[r]** by hand. The target blocks and the changes to the roadmap are in `PLAN.json`.

## § 1. The question

### 1.1 What the text says

| line | |
|---|---|
| 184 | « the tangent bundle of the Teichmüller space of a punctured surface parametrizes globally hyperbolic Cauchy-maximal and Cauchy-compact locally Minkowski manifolds with extreme BTZ » |
| 253 | Mess: « is naturally identified with the tangent bundle of the Teichmüller space of Σ » |
| 286–288 | Bonsante–Seppi: « parameterize […] by the tangent bundle of Teichmüller space of Σ* » |
| 291, 1648 | the theorem: « The deformation space of […] manifolds homeomorphic to Σ × R with exactly s marked singular lines can be identified to the tangent bundle » |
| 297 | Troyanov–Hulin: Teichmüller space « can be naturally identified with the deformation space of hyperbolic metrics on Σ admitting exactly s conical singularities », angle 0 a cusp |
| 317–318 | « Hol ∘ reg defines a well defined map from the deformation space […] to the tangent bundle »; « the holonomy given by a point of this moduli space *admissible* » |
| 1131–1147 | the generators, `Γ`, « marked representation », « admissible » |
| 1159 | `ρ_L` is « the holonomy of a unique marked finite volume complete hyperbolic surface with exactly s cusps », « thus a point of the Teichmüller space » |
| 1161–1164 | Goldman: the tangent space above `ρ_L` is the set of the cocycles with `τ(c_i)` normal to the fixed line, « equivalent to the statement that τ is tangent » |
| 1166–1168 | « identifies with the set of equivalence classes of admissible representations of π₁(Σ*) into isom(𝔼) » |
| 1172–1176, 1250 | the map `M_{g,s}(𝔼₀) → T T_{g,s}` is well defined, surjective |
| 1651–1655 | `M_{g,s}(𝔼)`, the manifolds « marked by Σ* × R »; injective, surjective, end of the proof |

Facts. « Deformation space » is not defined. No topology is put on it, and the proof shows injective and surjective, nothing more: « can be
identified » is proved as a bijection, by the holonomy. L.1167 does not name the group of the equivalence, nor an orientation of `Σ*`. The structure
group is `Isom₀` (l.261). The text describes `T T_{g,s}` itself as the admissible classes, and cites for it.

### 1.2 The three representations

| `T T_{g,s}` is | then a theorem | then a definition | cited | |
|---|---|---|---|---|
| (a) classes of admissible `ρ` under `Isom₀`, one orientation fixed | hol_map, surjective, the main theorem | l.1166 has no content left | that this set is the tangent bundle (Goldman, Troyanov–Hulin): in prose, as in the text | a bijection. The set has the quotient topology; the deformation space has none in the text |
| (b) classes of `(ρ_L, τ)`, `ρ_L` discrete, faithful, parabolic at the `c_j`, `τ` a tangent cocycle | the same, and l.1166 becomes linear algebra: `ρ = (ρ_L, τ)`, conjugation by a translation adds a coboundary | the bundle with its projection to the classes of `ρ_L` | the same, moved to « the classes of `ρ_L` are Teichmüller space » (l.1159, l.1161) | a bijection, and linear on the fibres |
| (c) marked hyperbolic metrics with cusps, and the tangent bundle of that manifold | the main theorem, l.1166 cited as a hypothesis | – | Troyanov–Hulin and Goldman, as statements | a smooth manifold; not in mathlib, not in the hub: a package |

(a) and (b) are one set. (b) is worth a corollary in `DeformationSpace.lean`; it is where l.1159–1164 is checked. A form « for every type `T` with a
bijection `e : T ≃` the classes » should not be written: a hypothesis with no content, which looks like a citation and is none.

### 1.3 The two copies: right, and a theorem for s ≥ 1

**[k]** `two_copies`. For all `g`, `s`, put `P_j = c₁⋯c_j`, `Q_i = ∏_{k≤i}[a_k,b_k]`. The map
`r(c_j) = P_{j−1} c_j⁻¹ P_{j−1}⁻¹`, `r(a_i) = Q_{i−1} b_i Q_{i−1}⁻¹`, `r(b_i) = Q_{i−1} a_i Q_{i−1}⁻¹` respects the relation of l.1140 and is an
involution (`flip_flip`). If `ρ` is admissible, `ρ ∘ r` is. If moreover `s ≥ 1`, no `k ∈ Isom₀` conjugates `ρ` to `ρ ∘ r`: a parabolic element of
`SO₀(1,2)` is not conjugate to its inverse (`not_conj_inv`). So the two auditors are right: as printed, with `Isom₀`, the set of l.1167 is not
connected in any topology that keeps the direction, and it has two points for `(0, 3)`, where `T T` is one point.

**[r]** There are no more than two copies, that is, all the `ρ_L(c_j)` turn in one sense: by the count of § 2, step 9. For `s = 0` the two are told
apart by the Euler number; not compiled.

The marked manifolds are doubled in the same way, for a marking may be composed with `r`. So `Hol ∘ Reg` is a bijection with the orientation free as with
it fixed.

### 1.4 One formulation that serves every answer

> **Core theorem.** Let `s ≥ 1`, `2g − 2 + s > 0`. `Hol ∘ Reg` is a bijection from the marked manifolds `(M, μ)`, `μ` a
> `GX.HolonomyPrinted.Marking`, up to isomorphism, onto the admissible `ρ : Γ → Isom₀`, up to conjugation by `Isom₀`; and `μ` is direct if and only if `ρ` is.

Fixing the orientation is the restriction to the direct ones. Leaving it free is the theorem itself. Dividing by the reflections of `ℍ²`, or by `r`, on
both sides gives sets in canonical bijection with the direct ones **[r]**. (b) is a change of notation. (c) is the composition with the cited identification.

**My opinion: the master can rule it by DEC-213.** The grounds are those DEC-213 names: two notions, direct and free, both defined, one of record, their
relation a theorem; « a result of a theory the hub does not cover » left as a citation. No answer among (A), (B) changes a proof. The statement of record
I would take is the direct one, with l.1166 left « cited, not formalized » and never marked as certified.

**The other side.** It is the main theorem of the paper, and the words « tangent bundle of the Teichmüller space » leave the Lean statement: a reader may
say that what is certified is a proposition about representations. To add « one orientation » to l.1166 may be seen as a correction, and corrections are
the author's (DEC-213, last sentence); against this, l.1167 names no group and « Teichmüller space of Σ* » supposes, for most authors, an orientation, so
the text can be read as true. The target is marked « author » since November. A cheap way out: rule it, and put it in the list of what the author reviews.

DEC-213 does not cover OQ-223 (`s ≥ 1`), which is a hypothesis added to the theorem. The headline waits on that one in any case.

### 1.5 The question, if it is put

`PLAN.json`, `question`; it replaces the one of the roadmap, which does not speak of the orientation.

## § 2. The surjectivity

### 2.1 The printed route, l.1181–1250

An ideal triangulation of `ρ_L∖𝕂`, a developing map on prisms, the map `φ`, the spears by hand, a Cauchy time function.

- It rests on l.1159: `ρ_L∖ℍ²` has finite area and exactly `s` cusps. Cited, and any other construction needs it too.
- The triangulation, its lift and its combinatorics have no Lean, here or in mathlib. For finitely many cusps and any genus this is a large layer.
- The leaves `t = cte` are piecewise linear and creased, where l.227 asks a smooth surface; there is a step to add.
- **[r]** « Its restriction to any of its smooth subdivision is an orientation preserving embedding » needs a bound on `dφ` near the vertices, where
  `t dφ` is large and `dφ` degenerates; I have not checked it.

### 2.2 The proposed route

The same geometry, `κx` plus a correction that is constant at the cusps, without triangles:

> `S_κ = { κx + f(x) : x ∈ ℋ }`, with `f : ℋ → 𝕄` smooth, `f(ρ_L(γ)x) = ρ(γ) f(x)`, `f = p_c` near the cusp `c`, `p_c` a fixed point of `ρ(c)`.

The tangency of l.1135 is exactly the existence of `p_c`. `|df(v)|_x ≤ C|v|` for the form `⟨v,v⟩ + 2⟨v,x⟩²`, which `ρ_L` respects, by compactness off
the cusps and `df = 0` in them.

**[k]** `spread`. Along a geodesic from `x` to `y` of length `L`, the increment of `P = κx + f` has
`⟨ΔP,ΔP⟩ ≥ (κ − 2C)²(e^L − 1)(1 − e^{−L})`. So `S_κ` is acausal for `κ > 2C`: a global statement from one integral, with no theorem on local surfaces.

Against the suggestion « take `Γ∖Ω⁺` of the limit set »:

- `GX.btz_uniformization_regFuture` starts from `M`. It does not give `Ω⁺ ≠ ∅` for a given `ρ`. The library makes `Ω` from an invariant surface
  (`Causal.Flat.CCAction Γ S`, then `bcor_loxo_proper_both`, `blem_loxregular`), so a surface is needed first, and `S_κ` is one.
- `Ω⁺` of the limit set can be larger than the domain of dependence of `S` (for a group of the second kind), so `Γ∖S` is not known to be a Cauchy surface of
  it when it is not compact. I use the interior `D(S)` of the domain of dependence, and pass to a Cauchy-maximal extension at the end.
- The maximal BTZ-extension exists (`Causal.SingularComponents.exists_btzMax`), but does not say that it has a line at each cusp. To show it one must put
  the line by hand, so the filling is needed; and once there, the maximal extension is not.

### 2.3 What is strict, what is missing

| fact | state |
|---|---|
| quotient of `Ω(S)`, globally hyperbolic, for a surface `S` with a free proper action | [l] `Causal.Flat.Lox.bcor_loxo_proper_both` |
| `ℋ` is such a surface | [l] `Causal.Flat.ccPrime_graph_hyperboloid` |
| holonomy of a quotient | [l] `GX.BTZHolInj.exists_devPair_of_isQuotientOf` |
| gluing of a tube with its line, Hausdorff | [l] `btzlem_extension_hausdorff`, `exists_glued` |
| the glued manifold is causal | [l] `btzcor_GH_causal` |
| the cap | [l] `GX/BTZ/CuspCap.lean` |
| Cauchy-maximal extension; holonomy, loops, injectivity on `π₁` along it | [l] `exists_cauchyMax`; `holonomy_regIncl`, `IsLoopAround.map_regIncl`, `injective_map_regIncl` |
| the surface `S_κ`, its null-saturation | missing: step 2 |
| `D(S)` and its quotient | missing: step 3 |
| the tube in `D(S)`, disjoint from its translates | missing: step 4; its two inequalities are [k] |
| compact diamonds and compact Cauchy surface after the filling | missing: steps 5, 6 |
| finite area with exactly `s` cusps, from l.1139 alone | missing: steps 1, 8, 9 |
| `f` | missing: step 10 |

### 2.4 The finite area without citation [r]

`x` is well placed if some `γ`, `j` have `−⟨x, ρ_L(γ)u_j⟩ ≤ t`; l.1159 is used only as « for some `t` every `x` is ». The relator
`∏[a_i,b_i]∏c_j` is a closed polygon with its vertices in one orbit `Γo`. Cut it in triangles from `o`; on the side `(w, w c_j)` put a triangle with
third vertex the null ray fixed there. All the sides cancel in pairs modulo `Γ`, so the number of translated triangles over a generic point, counted with
orientation, is a constant `d`. Near `u_j` only the translates of the `j`-th added triangle under the stabilizer `⟨q⟩` count: with `c_j = q^{k_j}` they
give `±k_j`. This uses that `u_i`, `u_j` are not in one orbit, `i ≠ j`, which is algebra in `Γ` (step 1). `k_j ≠ 0`, so `d ≠ 0`: the triangles cover
`ℍ²`, and the added ones lie in horoballs of bounded depth. All the `k_j` are equal to `±d`: one sense for all; and `k_j = ±1`, since `c_j` is no proper power.

*Would be refuted by* an admissible `ρ` with a quotient of infinite area. I know none: the generators `x`, `x²y` of the level 2 group
(AUDIT-1 and AUDIT-2 of T-btz-holonomy-printed) are excluded by « parabolic ». If step 9 proves too long, its conclusion can be a hypothesis named after l.1159, cited to
Troyanov–Hulin; steps 10–14 do not change.

### 2.5 The targets, in order

| | target | file `GX/BTZ/` | lines | waits on |
|---|---|---|---|---|
| 1 | T-btz-surj-peripheral | `SurfaceGroupPeripheral.lean` | 350, 130 written | **now** |
| 2 | T-btz-surj-kappa-surface | `KappaSurface.lean` | 800 | **now** |
| 3 | T-btz-surj-domain-quotient | `DomainQuotient.lean` | 400 | **now** |
| 4 | T-btz-surj-cusp-tube | `CuspTube.lean` | 500 | **now** |
| 5 | T-btz-surj-cusp-fill | `CuspFill.lean` | 650 | **now** |
| 6 | T-btz-surj-fill-cauchy | `CuspFillCauchy.lean` | 600 | 3, 5 |
| 7 | T-btz-cauchy-compact-instance | `LevelTwoInstance.lean` | 450 | 3, 4, 5, 6 |
| 8 | T-btz-surj-signed-count | `SignedCount.lean` | 500 | **now** |
| 9 | T-btz-surj-cusp-cover | `CuspCover.lean` | 800 | 1, 8 |
| 10 | T-btz-surj-potential | `CuspPotential.lean` | 600 | 2, 9 |
| 11 | T-btz-surj-construct | `SurjConstruct.lean` | 600 | 1–4, 6, 10 |
| 12 | T-btz-surjective | `Surjective.lean` | 500 | 11, 13, the representation |
| 13 | T-btz-hol-map | `DeformationSpace.lean` | 400 | the representation |
| 14 | T-btz-headline | `Headline.lean` | 300 | 12, 13, OQ-223 |

About 7450 lines, estimated, against no estimate for the printed route, whose first item is the triangulated surface. The first four to send: 5, 4, 3, 2.
Steps 1 to 11 do not wait on the author. Greatest risks: the compact diamonds of step 5, the null-saturation of step 2, the local finiteness of step 9.

Step 12, from step 11: the maximal Cauchy extension `N`. Its lines are those of `M`, since each meets the Cauchy surface of `M`; `π₁(reg M) → π₁(reg N)` is
onto by the retraction (`exists_retraction`). Step 14: the injectivity is `GX.BTZHolInj.hol_injective`, whose hypotheses do not ask the direction; it is
stated for the charted class and is to be carried by `GX.E0Class.IsSame`.

### 2.6 A Cauchy-compact instance with a BTZ line

Yes, at step 7, after steps 3 to 6 and before the general theorem. For a linear holonomy `f = 0`, `S = ℋ`, `D(S) = I⁺(0)`, all `p_c = 0`; the finite area
of a subgroup of finite index of `PSL₂(ℤ)` is in mathlib (`ModularGroup.exists_smul_mem_fd`). It serves the files that disclose that there is none:
`CommonRegPrinted`, `EGeZeroAbsMax`, `HolInjective`, `HolonomyPrinted`, `HolonomyPrintedCor`. The full hypotheses of l.1153, with a `Marking` for
`(0, 3)`, need in addition that the two generators of the level 2 group are free (ping-pong, in mathlib).

### 2.7 The text, for the findings

- l.1167: as printed, with `Isom₀`, the set is two copies of `T T_{g,s}` for `s ≥ 1` (§ 1.3).
- l.1194: « Since ρ_L is faithful, the u_i are distinct »: true, by the algebra of step 1; faithful alone does not say it in one word.
- l.1250: `reg ∘ Hol` is written for `Hol ∘ reg`; and the proof ends with a manifold that is not said Cauchy-maximal (l.318 says how to conclude).
- l.1133, 1149, 1161: `π₁(Σ)`, `τ(x_i)` for `π₁(Σ*)`, `τ(c_i)`.

## § 3. What would settle this plan

§ 1: one DEC row, or the author's answer; the core theorem is the same. § 2: steps 2 to 5 compiled. If step 5 fails, the filling can be replaced by the
model in the quotient of `D(S) ∪ (the lines)`, as T-gx-uniformization-via-btz considered.
