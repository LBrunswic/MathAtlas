---
id: 0343
title: The ladder lints undated Lean line references: write Causal/X.lean:N with a sha, or the name
kind: convention
created: 2026-11-28
---
`tools/ladder.py check` refuses a Lean line reference in a ladder comment or string (`statement`, `under`, `what`, `note`, a `dual` table) whose paragraph carries no commit annotation (T-tool-ladder-lineref-lint; the schema docstring's "Line references"). A reference is `Causal/X.lean:N` (or `:N–M`, `#LN`), `Causal.X:N`, or a bare `:N` after one in the same paragraph with no other file between. A comment paragraph is a run of consecutive `#` lines, ended by an empty `#` line, a non-comment line or a new `* `/`- ` item; a string paragraph is a run of non-blank lines, so a note citing a line needs its own date. An annotation is a 7–40-character lowercase hex word with a digit, anywhere in the paragraph (not looked up in git: the public mirror rewrites history). TeX and reference-text lines never count. Limits: one sha dates a whole paragraph, and the change-log runs are long (a 265-line run), so break them with an empty `#` line; a Lean path with no line followed by a bare `:N` reads like a text reference and is not caught, so write `Causal/X.lean:N` or cite the name. `load()` returns a `Loaded` dict carrying `.text`; a ladder from `tomllib.loads` or built in memory is linted only when passed `check(…, text=…)`.
