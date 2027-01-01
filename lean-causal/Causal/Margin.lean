import Causal.LadderLocal

/-!
# One relation: what is before with a margin

Layer 1: no model. No paper label is certified. The author approved on 2027-01-01 that Part I of the lecture notes
`lectures/ett` is rebuilt on the relations `≤_U` alone. This module gives what replaces `≪`:

> We write $x\prec_Uy$, and say that $x$ is before $y$ *with a margin*, if $y$ is in the interior of $J^+_U(x)$.

Nothing here reads `C.lt`, but in § 3, which compares.

## What is proved

* `Causality.Margin`: `x ≺_U y`. Half of push-up is free (`Margin.of_le_left`); the other half, `Margin.of_le_right`, is the
  openness of the futures of the open sets, `Causality.FutureOpen` (`def:causally_open_spacetime_open`, its future half).
  A tarentin spacetime of this kind has the past with a margin dense in the past (`Jminus_subset_closure_margin`).
* **`Causality.chronology`**: assume `CausallyOpen`, and that each point of an open set `U` is a limit of points of the
  interiors of its past and of its future in `U` (`InteriorNeighbours`). Then `≺` is symmetric under time reversal
  (`margin_iff_dual`), and `(≤, ≺)` is a causality, with the push-up property and chronal neighbours.
* **`rel_iff_margin`**: conversely, `≺` is the only relation which can play this part. **`lt_iff_margin`**: in particular, if a causality `(≤, ≪)` has the push-up property and chronal neighbours, then `≪ = ≺`, so `≪` is
  determined by `≤` (`lt_iff_lt_of_le_iff`), and the two hypotheses above hold.

## Hypothesis checklist

| the notes | here |
|---|---|
| `≺_U` on every open set | ✓ |
| causally open: `J^±_U(V)` open, `V ⊂ U` open | ✓ `CausallyOpen`, as in the paper |
| each event is a limit of `Int J^±_U(x)` | ✓ `InteriorNeighbours`: a point in every open `U ∋ x` (equivalent, `U` being arbitrary) |

## SCOPE (disclosed)

* A point whose past has an empty interior (the BTZ lines of `𝔼₀`) is excluded from § 2 and § 3, and not from § 1.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter TopologicalSpace Relation

universe u

namespace Causality

variable {M : Type u} [TopologicalSpace M]

/-! ## 1. Before, with a margin -/

/-- `x ≺_U y`: **`x` is before `y` with a margin**, `y` is in the interior of `J⁺_U(x)`. -/
def Margin (C : Causality M) (U : Opens M) (x y : M) : Prop := y ∈ interior (C.Jplus U {x})

/-- The future of an open set of `M` is open. -/
def FutureOpen (C : Causality M) : Prop := ∀ V : Opens M, IsOpen (C.Jplus ⊤ V)

/-- The past of an open set of `M` is open. -/
def PastOpen (C : Causality M) : Prop := ∀ V : Opens M, IsOpen (C.Jminus ⊤ V)

/-- Each point `x` of an open `U` has points of `U` in the interiors of its past and of its future in `U`. As `U` is arbitrary,
`x` is a limit of such points. -/
def InteriorNeighbours (C : Causality M) : Prop :=
  ∀ U : Opens M, ∀ x ∈ U, (interior (C.Jminus U {x})).Nonempty ∧ (interior (C.Jplus U {x})).Nonempty

variable {C D : Causality M} {U V : Opens M} {x y z : M}

theorem CausallyOpen.futureOpen (h : C.CausallyOpen) : C.FutureOpen := fun V => h.1 ⊤ V le_top

theorem CausallyOpen.pastOpen (h : C.CausallyOpen) : C.PastOpen := fun V => h.2 ⊤ V le_top

theorem dual_futureOpen : C.dual.FutureOpen ↔ C.PastOpen := Iff.rfl

theorem dual_pastOpen : C.dual.PastOpen ↔ C.FutureOpen := Iff.rfl

theorem dual_interiorNeighbours : C.dual.InteriorNeighbours ↔ C.InteriorNeighbours :=
  ⟨fun h U x hx => (h U x hx).symm, fun h U x hx => (h U x hx).symm⟩

theorem margin_iff_mem_nhds : C.Margin U x y ↔ C.Jplus U {x} ∈ 𝓝 y := mem_interior_iff_mem_nhds

theorem isOpen_margin (U : Opens M) (x : M) : IsOpen {y | C.Margin U x y} := isOpen_interior

theorem Margin.le (h : C.Margin U x y) : C.le U x y := by
  simpa using interior_subset h

theorem Margin.mono (hVU : V ≤ U) (h : C.Margin V x y) : C.Margin U x y :=
  interior_mono (fun z hz => by simpa using C.le_mono hVU (by simpa using hz)) h

/-- Half of push-up is free. -/
theorem Margin.of_le_left (h : C.le U x y) (h' : C.Margin U y z) : C.Margin U x z :=
  interior_mono (fun w hw => by simpa using C.le_trans h (by simpa using hw)) h'

theorem Margin.trans (h : C.Margin U x y) (h' : C.Margin U y z) : C.Margin U x z := .of_le_left h.le h'

/-- The other half is the openness of the future of an open set. -/
theorem Margin.of_le_right_of_isOpen (hO : ∀ V : Opens M, V ≤ U → IsOpen (C.Jplus U V)) (h : C.Margin U x y)
    (h' : C.le U y z) : C.Margin U x z := by
  have hV : (⟨interior (C.Jplus U {x}), isOpen_interior⟩ : Opens M) ≤ U := fun w hw =>
    C.le_mem_right (show C.le U x w by simpa using interior_subset hw)
  refine interior_maximal ?_ (hO _ hV) ⟨y, h, h'⟩
  rintro w ⟨v, hv, hvw⟩
  have : C.le U x v := by simpa using interior_subset hv
  simpa using C.le_trans this hvw

theorem FutureOpen.margin_of_le_right (hO : C.FutureOpen) (h : C.Margin ⊤ x y) (h' : C.le ⊤ y z) : C.Margin ⊤ x z :=
  h.of_le_right_of_isOpen (fun V _ => hO V) h'

/-- **The past with a margin is dense in the past**, on a tarentin spacetime where the futures of open sets are open. -/
theorem Tarentin.Jminus_subset_closure_margin (hT : C.Tarentin) (hO : C.FutureOpen) (x : M) :
    C.Jminus ⊤ {x} ⊆ closure {z | C.Margin ⊤ z x} := by
  intro y hy
  rw [mem_closure_iff_nhds]
  intro N hN
  obtain ⟨p, hp, q, -, hx⟩ := hT y N hN
  exact ⟨p, hp, hO.margin_of_le_right (interior_mono (fun w hw => hw.2) hx) (by simpa using hy)⟩

/-- Conversely, if the past with a margin grows along `≤` and is adherent to each point, the futures of open sets are open. -/
theorem futureOpen_of_margin (hd : ∀ x, x ∈ closure {z | C.Margin ⊤ z x})
    (hm : ∀ x y z, C.le ⊤ x y → C.Margin ⊤ z x → C.Margin ⊤ z y) : C.FutureOpen := by
  intro V
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨x, hx, hxy⟩
  obtain ⟨z, hzV, hz⟩ := mem_closure_iff_nhds.1 (hd x) V (V.isOpen.mem_nhds hx)
  exact mem_of_superset (margin_iff_mem_nhds.1 (hm x y z hxy hz)) fun w hw => ⟨z, hzV, by simpa using hw⟩

/-! ## 2. The second relation, recovered -/

/-- `≺` is the same relation for the opposite causality. -/
theorem margin_iff_dual (hO : C.CausallyOpen) (hI : C.InteriorNeighbours) :
    C.Margin U x y ↔ C.dual.Margin U y x := by
  have key : ∀ (D : Causality M), D.CausallyOpen → D.InteriorNeighbours → ∀ x y, D.Margin U x y → D.dual.Margin U y x := by
    intro D hO hI x y h
    have hy : y ∈ U := D.le_mem_right h.le
    let W : Opens M := U ⊓ ⟨_, D.isOpen_margin U x⟩
    obtain ⟨w, hw⟩ := (hI W y ⟨hy, h⟩).1
    have hwy : D.le W w y := by simpa using interior_subset hw
    have hxw : D.le U x w := Margin.le (D.le_mem_left hwy).2
    refine interior_maximal ?_ (hO.2 U (W ⊓ ⟨_, isOpen_interior⟩) (inf_le_left.trans inf_le_left))
      ⟨w, ⟨D.le_mem_left hwy, hw⟩, hxw⟩
    rintro v ⟨w', ⟨-, hw'⟩, hvw'⟩
    have : D.le W w' y := by simpa using interior_subset hw'
    exact ⟨y, rfl, D.le_trans hvw' (D.le_mono inf_le_left this)⟩
  refine ⟨key C hO hI x y, fun h => ?_⟩
  exact key C.dual ⟨hO.2, hO.1⟩ (dual_interiorNeighbours.2 hI) y x h

/-- **The second relation, recovered from the first one.** On a causally open spacetime whose points are limits of the interiors of
their pasts and futures, `(≤, ≺)` is a causality. -/
def chronology (C : Causality M) (hO : C.CausallyOpen) (hI : C.InteriorNeighbours) : Causality M where
  le := C.le
  lt := C.Margin
  le_mem_left := C.le_mem_left
  le_mem_right := C.le_mem_right
  lt_mem_left h := C.le_mem_left h.le
  lt_mem_right h := C.le_mem_right h.le
  le_refl := C.le_refl
  le_trans := C.le_trans
  lt_trans := Margin.trans
  le_mono := C.le_mono
  lt_mono hVU _ _ h := Margin.mono hVU h
  le_of_lt := Margin.le
  isOpen_lt_right U x := C.isOpen_margin U x
  isOpen_lt_left U x := by
    simp only [margin_iff_dual hO hI]
    exact C.dual.isOpen_margin U x
  glues W S hS V hV x y := by
    refine ⟨fun h => ((C.glues W S hS V hV x y).1 h), fun h => ?_⟩
    have hy : y ∈ V := C.le_mem_right h.le
    -- one step back along `≤`, pushed forward
    have step : ∀ a b : M, (∃ O ∈ S, C.le (V ⊓ O) a b) → TransGen (fun a b => ∃ O ∈ S, C.Margin (V ⊓ O) a b) b y →
        TransGen (fun a b => ∃ O ∈ S, C.Margin (V ⊓ O) a b) a y := by
      rintro a b ⟨O, hOS, hab⟩ hby
      have push : ∀ c, (∃ O' ∈ S, C.Margin (V ⊓ O') b c) → ∃ b', C.Margin (V ⊓ O) a b' ∧
          ∃ O' ∈ S, C.Margin (V ⊓ O') b' c := by
        rintro c ⟨O', hO'S, hbc⟩
        let N : Opens M := (V ⊓ O) ⊓ ⟨_, C.dual.isOpen_margin (V ⊓ O') c⟩
        have hbN : b ∈ N := ⟨C.le_mem_right hab, (margin_iff_dual hO hI).1 hbc⟩
        obtain ⟨b', hb'⟩ := (hI N b hbN).2
        have hb'N : b' ∈ N := C.le_mem_right (show C.Margin N b b' from hb').le
        exact ⟨b', .of_le_left hab (Margin.mono inf_le_left hb'), O', hO'S, (margin_iff_dual hO hI).2 hb'N.2⟩
      rcases TransGen.head'_iff.1 hby with ⟨c, hbc, hcy⟩
      obtain ⟨b', h1, h2⟩ := push c hbc
      exact .head ⟨O, hOS, h1⟩ (TransGen.head'_iff.2 ⟨c, h2, hcy⟩)
    obtain ⟨O, hOS, hyO⟩ := hS y (hV hy)
    let N : Opens M := (V ⊓ O) ⊓ ⟨_, C.isOpen_margin V x⟩
    obtain ⟨w, hw⟩ := (hI N y ⟨⟨hy, hyO⟩, h⟩).1
    have hwN : w ∈ N := C.le_mem_left (show C.le N w y by simpa using interior_subset hw)
    have hwy : C.Margin (V ⊓ O) w y := Margin.mono inf_le_left ((margin_iff_dual hO hI).2 hw)
    have hxw := (C.glues W S hS V hV x w).1 (Margin.le hwN.2)
    clear hwN hw N h
    induction hxw using TransGen.head_induction_on with
    | single hab => exact step _ _ hab (.single ⟨O, hOS, hwy⟩)
    | head hab _ ih => exact step _ _ hab ih

theorem chronology_le (hO : C.CausallyOpen) (hI : C.InteriorNeighbours) : (C.chronology hO hI).le = C.le := rfl

theorem chronology_lt (hO : C.CausallyOpen) (hI : C.InteriorNeighbours) : (C.chronology hO hI).lt = C.Margin := rfl

/-- The relation recovered has the push-up property. -/
theorem chronology_pushUp (hO : C.CausallyOpen) (hI : C.InteriorNeighbours) : (C.chronology hO hI).PushUp :=
  pushUp_iff.2 fun U _ _ _ => ⟨fun h h' => h.of_le_right_of_isOpen (hO.1 U) h', fun h h' => .of_le_left h h'⟩

/-- Each point has points just before it and just after it for the relation recovered. -/
theorem chronology_chronalNeighbours (hO : C.CausallyOpen) (hI : C.InteriorNeighbours) :
    (C.chronology hO hI).ChronalNeighbours := by
  refine ⟨fun V v hv => ?_, fun V v hv => ?_⟩
  · obtain ⟨p, hp⟩ := (hI V v hv).1
    have h : C.Margin V p v := (margin_iff_dual hO hI).2 hp
    exact ⟨p, C.le_mem_left h.le, h⟩
  · obtain ⟨p, hp⟩ := (hI V v hv).2
    have h : C.Margin V v p := hp
    exact ⟨p, C.le_mem_right h.le, h⟩

/-! ## 3. Comparison with a given second relation -/

/-- **`≺` is the only candidate.** Let `R_U` be relations contained in `≤_U`, with open futures, which grow with `U`, such that
`x ≤_U y R_U z` implies `x R_U z`, and that every point `y` of an open `U` has a `z ∈ U` with `z R_U y`. Then `R = ≺`. No gluing is asked of `R`, and no openness of its pasts. -/
theorem rel_iff_margin (R : Opens M → M → M → Prop) (hle : ∀ U x y, R U x y → C.le U x y) (hopen : ∀ U x, IsOpen {y | R U x y})
    (hmono : ∀ U V, V ≤ U → ∀ x y, R V x y → R U x y) (hpush : ∀ U x y z, C.le U x y → R U y z → R U x z)
    (hnear : ∀ U : Opens M, ∀ y ∈ U, ∃ z, R U z y) : R U x y ↔ C.Margin U x y := by
  constructor
  · intro h
    refine interior_maximal (fun z hz => ?_) (hopen U x) h
    simpa using hle U x z hz
  · intro h
    obtain ⟨p, hp⟩ := hnear (U ⊓ ⟨_, C.isOpen_margin U x⟩) y ⟨C.le_mem_right h.le, h⟩
    exact hpush U _ _ _ (Margin.le (C.le_mem_left (hle _ _ _ hp)).2) (hmono _ _ inf_le_left _ _ hp)

/-- If `≪` has the push-up property and chronal neighbours, it is `≺`. -/
theorem lt_iff_margin (hP : C.PushUp) (hN : C.ChronalNeighbours) : C.lt U x y ↔ C.Margin U x y := by
  constructor
  · intro h
    refine interior_maximal (fun z hz => ?_) (C.isOpen_lt_right U x) h
    simpa using C.le_of_lt hz
  · intro h
    obtain ⟨p, hp, hpy⟩ := hN.1 (U ⊓ ⟨_, C.isOpen_margin U x⟩) y ⟨C.le_mem_right h.le, h⟩
    exact ((pushUp_iff.1 hP) U).2 (Margin.le hp.2) (C.lt_mono inf_le_left hpy)

/-- **The side of the future.** If `≪` has the push-up property and each point `x` of an open `U` has a point `z ≫_U x`, then `x ≪_U y` if and
only if `x` is in the interior of `J⁻_U(y)`. Nothing is asked of the chronological pasts, which may be empty. -/
theorem lt_iff_dual_margin (hP : C.PushUp) (hN : C.ChronalFutureNeighbours) : C.lt U x y ↔ C.dual.Margin U y x :=
  rel_iff_margin (C := C.dual) (fun U a b => C.lt U b a) (fun _ _ _ h => C.le_of_lt h) (fun U a => C.isOpen_lt_left U a)
    (fun _ _ h _ _ => C.lt_mono h) (fun U _ _ _ hab hbc => ((pushUp_iff.1 hP) U).1 hbc hab)
    (fun U y hy => (hN U y hy).imp fun _ h => h.2)

theorem interiorNeighbours_of_chronalNeighbours (hN : C.ChronalNeighbours) : C.InteriorNeighbours := by
  intro U x hx
  obtain ⟨p, -, hp⟩ := hN.1 U x hx
  obtain ⟨q, -, hq⟩ := hN.2 U x hx
  exact ⟨⟨p, interior_maximal (fun z hz => by simpa using C.le_of_lt hz) (C.isOpen_lt_left U x) hp⟩,
    ⟨q, interior_maximal (fun z hz => by simpa using C.le_of_lt hz) (C.isOpen_lt_right U x) hq⟩⟩

/-- **The second relation is determined by the first one**, under the push-up property and chronal neighbours. -/
theorem lt_iff_lt_of_le_iff (hle : ∀ U x y, C.le U x y ↔ D.le U x y) (hP : C.PushUp) (hN : C.ChronalNeighbours)
    (hP' : D.PushUp) (hN' : D.ChronalNeighbours) : C.lt U x y ↔ D.lt U x y := by
  rw [lt_iff_margin hP hN, lt_iff_margin hP' hN']
  have : C.Jplus U {x} = D.Jplus U {x} := by ext z; simp [hle]
  rw [Margin, Margin, this]

end Causality

end Causal
