import Causal.Remarks.SingularCBGRows.Setting
import Causal.Remarks.SingularCBGRows.Sub
import Causal.Remarks.SingularCBGRows.Corresponding
import Causal.Remarks.SingularCBGRows.Over
import Causal.Remarks.SingularCBGRows.Remarks

/-!
# ETT § 4 for singular flat spacetimes, row by row

Programme target `T-loc-singular-cbg-rows` (layer 3): the statements of ETT § 4 other than `theo:CBG`, for every singular flat spacetime, massive and BTZ lines included, on `CauchyExtension` and the a.e. morphisms. This module is a table; the labels are marked, and the printed
statements quoted, in the modules `Sub`, `Corresponding` and `Over`. The two remarks are not marked.

| row | form proved | declaration (`Causal.SingularCBG`) | ruling |
|---|---|---|---|
| `lem:C_ext_connexe` | printed | `c_ext_connexe` | DEC-60; true for the morphisms of DEC-17 too (`c_ext_connexe_causal`) |
| `prop:Cauchy_pgcd` | printed | `cauchy_pgcd` | DEC-60 |
| `prop:ppcm_Cauchy` | printed | `CommonSubExtension.ppcm_Cauchy` | DEC-60, DEC-156 |
| `lem:corresponding_K` | printed | `CommonSubExtension.corresponding_K` | DEC-60; DEC-153 changes nothing; true for the morphisms of DEC-17 too (`corresponding_K_causal`) |
| `cor:ext_continue` | printed | `CommonSubExtension.ext_continue` | DEC-60; for the printed `C`, so for that of DEC-153 |
| `cor:model_corresponding` | printed | `CommonSubExtension.model_corresponding` | DEC-60, DEC-155 |
| `prop:Cauchy_non_max` | as DEC-153 reads it; **false as printed** | `CommonSubExtension.cauchy_non_max`; `CommonSubExtension.not_cauchy_non_max_printed` | DEC-60, DEC-153 |
| `prop:C_connexe` | printed | `CommonSubExtension.C_connexe`; `CommonSubExtension.isClosed_Cdist` | DEC-60; true for both readings of `C` |
| `prop:Cauchy_point_min` | as DEC-153 reads it; the printed form is true and empty | `CommonSubExtension.cauchy_point_min`, `CommonSubExtension.cauchy_point_min_future`, `CommonSubExtension.cauchy_point_min_symm`; `CommonSubExtension.cauchy_point_min_printed` | DEC-60, DEC-153 |
| `rem:CBG_analytique` | assertion by assertion | `CommonSubExtension.t2Space_gluing`, `eq_of_eqOn`, `exists_isom_of_isMorOn`; `exists_not_t2Space_gluing` | DEC-60 |
| `rem:CBG_manquant` | assertion by assertion | `CauchyExtension.exists_maximal_cauchyExtension`, `mk_eq_continuum`, `exists_small_copy` | none needed |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
