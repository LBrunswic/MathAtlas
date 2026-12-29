import Causal.GluingCurves
import Causal.GluingTools
import Causal.Morphism
import Causal.DiamondConfinement

/-!
# The gluing field of lean-causal's `Causal.Causality`, for the causalities built in this package

Target `T-gx-causal-pin-bump-glues` (tooling, `roadmap/roadmap.toml`). Since DEC-167 and DEC-308 a
`Causal.Causality` carries the sheaf clause as a field, `glues : toPrecausality.Glues`: a relation of an open
set is a chain of relations of the members of any cover of it. This file has the four forms of the proof that
serve at several sites of `GX/BTZ/` and `GX/BBS/`; each is a lemma on precausalities, so that it can fill the
field. No label is marked, 0 `sorry`, standard axioms only.

## Main declarations

* `GX.glues_of_eq`: `≤` relates only equal points and `≪` is empty (`GX.diagCausality`,
  `GX.StableTime.pointCausality`).
* `GX.glues_of_homeomorph`: the relations are those of a precausality that glues, read along a homeomorphism
  (`GX.transportCausality`, `GX.btzTransportCausality`).
* `GX.glues_of_curveOn`: `x ≤_U y` when a curve of `U` for a family of relations `r`, over some segment
  `[a, b]`, `a ≤ b`, joins `x` to `y`, and `x ≪_U y` when one for `r'` over a non-trivial segment does
  (`GX.E0.causality`, `GX.btzJCausality`). From lean-causal's `Precausality.glues_of_curves`.
* `GX.transGen_cover_of_map`: a chain through a cover, carried by a map (`GX.sumCausality`,
  `GX.BTZTildeData.natCausality`); `GX.transGen_cover_segment`: a segment cut along a cover
  (`GX.StableTime.fibreCausality`).

## SCOPE (disclosed)

* Every relation here is one of a precausality already defined; nothing is said of a relation that does not glue.
* The other sites have their own proof next to them: `SingularChartStructure.precausality_glues`
  (`GX.BBS.SingularCausality`), `BTZTildeData.mem_regPart_of_lt` (`GX.BTZ.Manifolds`),
  `LorentzMetric.arcPrecausality_glues` (`GX.Lorentz.TemporalMetric`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal pinned there too.
-/

open Set TopologicalSpace Topology Relation

namespace GX

universe u v

variable {M : Type u} [TopologicalSpace M]

/-- A precausality whose `≤` relates only equal points and whose `≪` is empty glues. -/
theorem glues_of_eq {P : Causal.Precausality M} (hle : ∀ U x y, P.le U x y → x = y)
    (hlt : ∀ U x y, ¬ P.lt U x y) : P.Glues := by
  intro W S hS V hV x y
  refine ⟨fun h => ?_, fun h => (hlt _ _ _ h).elim⟩
  have hx := P.le_mem_left h
  obtain rfl := hle _ _ _ h
  obtain ⟨O, hO, hxO⟩ := hS x (hV hx)
  exact .single ⟨O, hO, P.le_refl ⟨hx, hxO⟩⟩

/-- A precausality whose relations are, along a homeomorphism `e`, those of a precausality that glues, glues. -/
theorem glues_of_homeomorph {Z : Type v} [TopologicalSpace Z] (e : M ≃ₜ Z) {P : Causal.Precausality M}
    {Q : Causal.Precausality Z} (im : Opens M → Opens Z) (him : ∀ U, (im U : Set Z) = e '' U)
    (hle : ∀ U x y, P.le U x y ↔ Q.le (im U) (e x) (e y))
    (hlt : ∀ U x y, P.lt U x y ↔ Q.lt (im U) (e x) (e y)) (hQ : Q.Glues) : P.Glues := fun W =>
  (Causal.Precausality.absolutelyMinimalOn_congr fun V _ x y =>
    have h := Q.pullback_le_lt_iff_of_injective e.injective (him V) x y
    ⟨(hle V x y).trans h.1.symm, (hlt V x y).trans h.2.symm⟩).2
    (Causal.Precausality.pullback_glues e.isOpenMap hQ W)

/-- A chain through a cover, carried by a map `f` whose image of a link is a link. -/
theorem transGen_cover_of_map {N : Type v} [TopologicalSpace N] {f : M → N} (tr : Opens N → Opens M)
    {r : Opens M → M → M → Prop} {R : Opens N → N → N → Prop} {S : Set (Opens N)} {V : Opens N}
    (h : ∀ O ∈ S, ∀ a b, r (tr V ⊓ tr O) a b → R (V ⊓ O) (f a) (f b)) {x y : M}
    (hxy : TransGen (fun a b => ∃ O ∈ tr '' S, r (tr V ⊓ O) a b) x y) :
    TransGen (fun a b => ∃ O ∈ S, R (V ⊓ O) a b) (f x) (f y) :=
  TransGen.lift f (fun a b => by rintro ⟨_, ⟨O, hO, rfl⟩, hab⟩; exact ⟨O, hO, h O hO a b hab⟩) hxy

/-- A segment of `ℝ` carried by a continuous map `f` into `V` is cut along a cover of `V`: `R O (f a) (f b)`
holds when `f` maps the segment between `a` and `b` into `O`. By lean-causal's two-way line. -/
theorem transGen_cover_segment {N : Type v} [TopologicalSpace N] {f : ℝ → N} (hf : Continuous f)
    {S : Set (Opens N)} {V : Opens N} {R : Opens N → N → N → Prop}
    (hR : ∀ O a b, (∀ τ ∈ uIcc a b, f τ ∈ O) → R O (f a) (f b)) (hS : ∀ z ∈ V, ∃ O ∈ S, z ∈ O)
    {a b : ℝ} (hV : ∀ τ ∈ uIcc a b, f τ ∈ V) :
    TransGen (fun p q => ∃ O ∈ S, R (V ⊓ O) p q) (f a) (f b) :=
  transGen_cover_of_map (Opens.comap ⟨f, hf⟩) (r := Causal.twoWayLinePre.le) (R := R)
    (fun O _ a b h => hR (V ⊓ O) a b fun _ hτ => h hτ)
    ((Causal.twoWayLinePre_glues (Opens.comap ⟨f, hf⟩ V) _ (fun z hz =>
      let ⟨_, hO, h⟩ := hS (f z) hz; ⟨_, mem_image_of_mem _ hO, h⟩) _ le_rfl a b).1 hV)

/-- A curve for `r` in `W` is a curve for the relations « a curve for `r` over a non-trivial segment joins
them »: near `t` it stays in `N`, and its restrictions join its points there. -/
theorem curveOn_joined_segment {r : Opens M → M → M → Prop} (hr : Causal.IsRelFamily r) {W : Opens M}
    {c : ℝ → M} {a b : ℝ} (hc : Causal.CurveOn r W c a b) :
    Causal.CurveOn (fun N x y => ∃ s s' : ℝ, s < s' ∧ ∃ c' : ℝ → M, Causal.CurveOn r N c' s s' ∧ c' s = x ∧ c' s' = y)
      W c a b where
  mem := hc.mem
  rel t ht N hN htN := by
    obtain ⟨l, u, hl, hu, hrel⟩ := hc.rel t ht N hN htN
    refine ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 =>
      ⟨s, s', h2, c, hc.restrict hs.1 hs'.2 hN fun σ hσ => ?_, rfl, rfl⟩⟩
    rcases hσ.2.lt_or_eq with h | rfl
    · exact hr.mem_left (hrel σ ⟨hs.1.trans hσ.1, hσ.2.trans hs'.2⟩ s' hs' (h1.trans_le hσ.1) h h3)
    · exact hr.mem_right (hrel s hs σ hs' h1 h2 h3)

/-- **A precausality of curves glues**: `x ≤_U y` when a curve of `U` for the family `r` joins `x` to `y` over
some `[a, b]`, `a ≤ b`, and `x ≪_U y` when one for the family `r'` does, over some `[a, b]`, `a < b`. -/
theorem glues_of_curveOn {P : Causal.Precausality M} {r r' : Opens M → M → M → Prop}
    (hr : Causal.IsRelFamily r) (hr' : Causal.IsRelFamily r')
    (hle : ∀ U x y, P.le U x y ↔
      ∃ a b : ℝ, a ≤ b ∧ ∃ c : ℝ → M, Causal.CurveOn r U c a b ∧ c a = x ∧ c b = y)
    (hlt : ∀ U x y, P.lt U x y ↔
      ∃ a b : ℝ, a < b ∧ ∃ c : ℝ → M, Causal.CurveOn r' U c a b ∧ c a = x ∧ c b = y) : P.Glues := by
  refine P.glues_of_curves (fun U x y h => ?_) fun U x y h => ?_
  · obtain ⟨a, b, hab, c, hc, rfl, rfl⟩ := (hle _ _ _).1 h
    rcases hab.lt_or_eq with hab | rfl
    · exact ((curveOn_joined_segment hr hc).imp fun N x y ⟨s, s', hs, h⟩ =>
        (hle N x y).2 ⟨s, s', hs.le, h⟩).exists_unit hab
    · exact Causal.CurveOn.exists_const (fun _ => P.le_refl) (hc.mem a ⟨le_rfl, le_rfl⟩)
  · obtain ⟨a, b, hab, c, hc, rfl, rfl⟩ := (hlt _ _ _).1 h
    exact ((curveOn_joined_segment hr' hc).imp fun N x y h => (hlt N x y).2 h).exists_unit hab

end GX
