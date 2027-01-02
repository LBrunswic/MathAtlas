---
id: 1478
title: A product N × E of a singular manifold: one structure, and Sing(N × E) = Sing(N) × E (GX.Leaf.ProdModel.sing_prod); a chart of N × E compatible with the products φ × id descends to N
kind: pattern
created: 2027-01-02
---
Found by T-gx-sheet-type. GX/BBS/LeafModel.lean. ProdModel: σ : X × E ≃ₜ X′ and, for each g of G, an element ρ g of G′ acting as g × id. existsUnique_prod, sing_prod, eq_of_charts_subset (an atlas of N of portly support is enough), isAEMorphism_prodMap, for any rigid pairs; GX.IsPortly.prod_univ, GX.IsSkeletal.prod_univ. Proof to copy (exists_chart_of_compatible): on a connected box B × C the regular part (B ∩ Reg N) × C is connected, so the element g with ψ = g σ(φ × id) is one element up to ρ(G); then σ⁻¹g⁻¹ψ is f × id by density, and f is the chart. N may fail to be a topological manifold with N × E one: this does not matter, the charts are asked to be compatible with the products.
