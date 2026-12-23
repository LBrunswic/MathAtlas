---
id: 1057
title: `exact absurd ⟨a, b⟩ h` inside `first`: a mismatch is an error, not a failure
kind: pattern
created: 2026-12-23
---
Found by T-bbs-thierry-assembly. In `first | exact absurd ⟨a, b⟩ h | …`, where the type of `⟨a, b⟩` is known only from `h`, a mismatch inside the anonymous constructor is reported as an error and the next alternative is not tried. Write `exact (h ⟨a, b⟩).elim`: it fails cleanly and `first` goes on.
