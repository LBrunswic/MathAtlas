---
id: 0062
title: "Maximal developments as unions, and what the existence hypothesis is"
kind: pattern
created: 2026-12-23
---
- For a subluminal equation and `S` acausal for Minkowski's metric, the union of the GHDs of one function is a GHD (`WaveData.IsGHD.iSup`), and the same for m-GHDs (`WaveData.IsMGHD.iSup`): `Lorentz/SubluminalMughd.lean`. No connected overlap is asked. For two GHDs of any equation, whose intersection is a GHD: `WaveData.IsGHD.sup`.
- Every GHD contains an m-GHD (`WaveData.IsGHD.exists_isMGHD_le`), which is a UGHD (`IsMGHD.isUGHD_of_isAchronal`). So the MUGHD exists if and only if a GHD does (`WaveData.exists_isMUGHD_iff`).
- When a greatest element is constructed, compare it with the other maximality notions of the paper before asking a question: they are equivalent here (`WaveData.isMaximalMGHD_tfae`).
- Name a cited hypothesis after what the source is cited for. ERS cite the literature for local solutions near a point of `S` (`ghd_02_19.tex:1012`), not for Theorem 4.75, except on `{t = 0}` (`:1007`). `hex`, « the data have a GHD », is Theorem 4.75 for these data.
