# T-gx-scatter-glue: plan

**Statement aimed at** (`GX.ScatterGlue.exists_collision`, `GX/BBS/ScatterGlue.lean`).
Data: a singular HS-surface `(X, A)` with a past hyperbolic region `H₋` which is an open disc, `closure H₋` compact, `frontier H₋ = Z₋` a circle without singular point (`IsLightDisc A H₋ Z₋ false`); the same `(Y, A')`, `H₊`, `Z₊`, future.
`h : Z₋ ≃ₜ Z₊` projective: in charts, `e' (h y) = −(g • e y)` along the circle, one `g ∈ SO₀(1,2)` near each point. A lifted holonomy of `Z₋` is elliptic or central. `ε = ±1`.
Then there are a surface `(S, B)` and open homeomorphisms `F₋ : X ⇀ S`, `F₊ : Y ⇀ S`, defined near `closure H₋`, `closure H₊`, such that
1. `B` is `GX.AnnulusIso.IsRegularSphere`: a causal HS-sphere, in situation 1 (`ThierryRegular`), all singular points time-like;
2. `Thierry.RegularPicture B T (F₋ H₋) (F₊ H₊) (F₋ Z₋) (F₊ Z₊)`, `F₋`, `F₊` isomorphisms of record;
3. for `p ∈ T`, `z ∈ Z₋`: the `ε`-leaf of `p` comes from `F₋ z` if and only if it goes to `F₊ (h z)`.
Companion: if the two circles have conjugate lifted holonomies, a projective `h` exists; if `h` is projective, the holonomies are the same.

**What « a disc » is.** A disc with a collar: a region of some HS-surface, not a complete metric on an open disc. Every disc of a collision is of this kind. The collar is used once, to read `h` near the circle.

**What the library gives.** `AnnulusCollar.exists_homeo_of_germs` (gluing of germs along a closed set); `HSSingularities.rp1Iso_iff_conj` (circles with conjugate holonomies are isomorphic); `EndsProjective.existsUnique_projectiveEnds` (the map of the leaves); `CollaredDisc`, `ClosedDiscs` (closed discs); `LiteralSphere.exists_model` (`𝔢(L_Θ)` is a regular sphere with its picture).
The surgery of § 7.2 works on `e(Σ)` and goes the other way (a cylinder is replaced by a collision); `GX.Adjoin` is for lines. Neither is needed.

**Route.** No quotient. Take `S = 𝔢(L_Θ)`, an HS-sphere with an annulus `T` of angle `Θ`, and keep the space and `T`.
1. Collar: a projective map of two circles of light extends to an isomorphism `Ψ` of neighbourhoods (germs in `SO₀(1,2)` are determined on an arc of `∂ℍ²`).
2. `k : Z₋ ≃ C₋(S)` projective, `h₀ : C₋(S) ≃ C₊(S)` by the leaves, `k' = h₀ k h⁻¹ : Z₊ ≃ C₊(S)`.
3. `closure H₋ ≃ₜ closure Hm(S)` extending `k` (both are closed discs), continued outside by `Ψ`: an open homeomorphism `F₋`. The same for `F₊`.
4. Carry the structure of `X` by `F₋`, of `Y` by `F₊`, keep the one of `S` on `T`. On the overlaps, in `T`, the maps are `Ψ`, `Ψ'`, isomorphisms.
5. Regions, sphere, leaves: the space is the same, the leaves are in `T`. A closed causal curve is in `T`.

**Where the difficulty is.** Step 1 and the bookkeeping of step 4. **Left out**: a lifted holonomy without fixed point which is not elliptic (`δ^k` times a boost or a null turn, `k ≥ 1`); it needs another model annulus, and does not occur for positive masses. A disc given by its complete metric: one must first prove that it has a collar.
