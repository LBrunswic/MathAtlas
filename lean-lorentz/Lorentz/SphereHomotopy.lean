import Lorentz.SphereHomotopy.Examples

/-!
# Timelike homotopies in `B × S^{d-1}`, `d ≥ 3`, with the metric `g_B + r² γ`

Programme target T-lor-warped-sphere-homotopy (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`). **No label is marked.** The common part of the proofs of Propositions 4.12 and 6.5 of
Sbierski 1507.00601 (Steps 2.1–2.4, `InexSchwarzschild2.tex:892–970`, and `:1519–1537`); neither Proposition is proved here; the first is in `Lorentz.ExteriorOneConnected`.

| file | what |
|---|---|
| `SphereHomotopy.Circle` | great circles, the point at a fraction of the shortest arc, piecewise C^m curves |
| `SphereHomotopy.Curves` | in the unit sphere of a Euclidean space of dimension `≥ 3`: a curve of bounded speed is homotopic to an arc of a great circle, the bound kept; antipodal ends included |
| `SphereHomotopy.Clock` | timelike segments of `g_B + r² h` for any fibre; the bound on the speed of the spherical part, as a clock |
| `SphereHomotopy.Theorem` | `timelikeHomotopic_circle`, `timelikeHomotopic_of_fst_eq`, `isFutureOneConnected_of_line` |
| `SphereHomotopy.Examples` | the parameter `∫ \|ω'\| / ∫ \|ω'\|` of the paper is C¹ and not always piecewise smooth; two orbits of the Schwarzschild exterior |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
