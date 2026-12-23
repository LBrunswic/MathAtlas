---
id: 1215
title: To compute the holonomy of a de Sitter annulus from an explicit model, compare two maps of the strip that read labelPt: LiteralSphere.holonomy_conj, exists_match, eqOn_of_reads
kind: pattern
created: 2026-12-23
---
Found by T-bbs-thierry-literal-sphere. GX/BBS/ThierryLiteralSphere.lean. GX.AnnulusNormalForm.exists_form gives a map Φ from the strip onto T that reads the points labelPt and has the powers of f as fibres. To identify f, write explicit maps on parts of the strip that read labelPt too (alpha on a band, beta about a cut leaf), match one of them with Φ at one point (exists_match: they agree near it up to one g in G̃) and propagate on a connected open set (eqOn_of_reads). The gluing rule of the model then gives an element of the group of the fibres, and injectivity on a fundamental part shows that it is f up to conjugation. The circles are not looked at, so light-like points on them cost nothing. Use b = true with PosposGlue.lab: that label is the second coordinate of the strip.
