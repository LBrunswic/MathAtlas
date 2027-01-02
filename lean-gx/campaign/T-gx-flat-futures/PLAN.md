# T-gx-flat-futures: plan

Where κ = −1 is used in the strict proofs.

* Vertex (`VertexOwnFutures`): only in the radial curves (`klt_radial`, `kle_radial`, from `klt_kStraight_smul`). The inclusions `⊆` and the trapping
  are for every κ already. So: the ray lemma for every κ, and the four equalities for every κ.
* Closed curves (`CTCOwn`): the first clause is for every κ. The second one (near the vertex) uses a dilation of AdS. At κ = 0 the dilation
  `[σ, r] ↦ [σ, c r]` is linear. So: a statement at κ = 0, without length.
* Sheets (`FutPastConverseAll`, `ClassisingAssembly`): n = 2 only, by `BiSusp`; the barrier is that of AdS. In dimension n + 1 there is no notion of
  future curve for `SingularGXStructure`. So: a new definition (that of the text), and a direct proof by convexity of the future cone. The counts
  of components come from those of `hypPart` (n = 2, no κ) by projection to the link.

Files: `BBS/FlatFutureVertex.lean` (2), `BBS/FlatFutureSheet.lean` (1).

Steps for (1): values of a point of a model `E(P, L)`; future curves of a flat manifold; the reading at a sheet point does not depend on the model
(`exists_isometry_of_germ`); `I⁺_U(x)` in `{r < ε} × V`; components of it = components of the future pages in `L`; counts by type; Misner.
