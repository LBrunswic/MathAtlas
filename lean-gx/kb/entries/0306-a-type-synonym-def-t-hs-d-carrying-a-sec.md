---
id: 0306
title: A type synonym `def T := HS d` carrying a second ChartedSpace instance avoids a ChartedSpa
kind: pattern
created: 2026-11-29
---
Found by T-bbs-kappa-suspension. A type synonym `def T := HS d` carrying a second ChartedSpace instance avoids a ChartedSpace diamond (GX.HSTwoChart). Charts must be typed as OpenPartialHomeomorph T (HS d) by a named def (GX.twoChartId), or instance search fails on the synonym.
