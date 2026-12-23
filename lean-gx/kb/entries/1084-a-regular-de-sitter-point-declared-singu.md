---
id: 1084
title: A regular de Sitter point declared singular is in S₂: LeafExtended.declareAt; HasCCC depends on the declared points
kind: pattern
created: 2026-12-23
---
Found by T-bbs-leaf-trapped-extended. declareAt A x is SingularChartStructure.declareSing at {x} through toChart and ofChart. For x ∈ A.regDeSitter its link is GammaLinkCircle.regular p, of type .trivialHolonomy 2 (exists_isApexLink_declareAt), so x ∈ sTwo (mem_sTwo_declareAt) and x has flow boxes (ApexFlowBox.exists_isFlowBox); regDeSitter_declareAt, sTwo_declareAt, isSingularHSSurface_declareAt give the rest. Closed causal curves avoid the singular points (OQ-139 (a)), so declaring a point can destroy one: Parabolic.ann has a closed causal curve (hasCCC_ann), and with one point of it declared singular it has none (not_hasCCC_surf). An example made in this way says nothing of the singularities of the paper, whose links have non-trivial holonomy.
