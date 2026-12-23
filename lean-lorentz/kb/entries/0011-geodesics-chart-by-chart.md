---
id: 0011
title: "Geodesics: work in a chart, glue by uniqueness; time statements by preconnectedness"
kind: pattern
created: 2026-12-23
---
- The spray is defined in a chart (`Metric.sprayIn`), and near the zero section one chart suffices.
- `IsPreconnected.induction₂'` turns a local statement about times into one on an interval.
- State `have h := HasFDerivAt.comp_hasDerivWithinAt ..` before giving it an expected type.
- Test a sign in Γ on a curved metric (`christoffel_conformal`): the flat instance cannot see it.
