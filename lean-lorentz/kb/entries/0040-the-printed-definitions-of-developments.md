---
id: 0040
title: "Sbierski's printed definitions of developments, bundled"
kind: pattern
created: 2026-12-23
---
- State a theorem on Sbierski's developments with `GHD E D` and `VacuumData K` (`Lorentz/PrintedDefinitions/`): Hausdorff, connected, d ≥ 1 and the constraints are fields. Prove it unbundled, with `IsGHD`, and translate with `GHD.isExtension_iff_isExtensionOf`, `GHD.isCGHDIn_iff`, `GHD.isMCGHD_iff`.
- Extension maps are unique (`GHD.IsExtensionMap.eq`): two GHDs that extend each other are isometric, and an extension between open sub-developments of M is an inclusion (`GHD.isExtension_restrict_iff`).
- An isometry of GHDs preserves the time orientation and commutes with the embeddings of the data; without the second, Def 2.2 does not descend to classes (`not_descends_without_data`).
- `GHD E D` is in the universe above the spacetimes. « The isometry class is a proper class » has no faithful form on types: do not try to prove it with `Small`.
