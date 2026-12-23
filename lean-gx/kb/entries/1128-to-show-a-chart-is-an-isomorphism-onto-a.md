---
id: 1128
title: To show a chart is an isomorphism onto a glued (G,X)-structure, factor it near each regular point through an embedding of one piece
kind: pattern
created: 2026-12-23
---
Found by T-bbs-ads-tachyon-singular. For a structure A on M glued from open sets U of ũAdS₃, and a map φ : e(𝔢(L)) ⇀ M that matches the singular sets, it is enough to give near each regular z₀ an embedding of structures k : U → M (SingularChartStructure.IsIsoEmbedding, e.g. isIsoEmbedding_glue_ι₁ or ι₂ composed with the carried inclusion), a map f to U continuous at z₀ with φ = k ∘ f near z₀, and g ∈ G₋₁ with adsCover (f z) = g • χ z near z₀, χ a κ-cone chart. Then adsCover_restrictOpens_chart and IsIsoEmbedding.exists_smul_eq finish, with one proof for all pieces (IsTachyonLine.lineChart_reads_kConeChart, isIso_lineChart; GX/BBS/AdSTachyonSingular.lean).
