---
id: 0344
title: On a keyed ladder a new causality- or pair-sort property needs its dual key in the same edit
kind: pitfall
created: 2026-11-28
---
`programme/ladder.toml` is keyed (all 24 causality- and pair-sort nodes carry `dual`), and since T-tool-ladder-dual-coverage `check` refuses a node of sort causality or pair without one: "property X: no dual key, on a keyed ladder (K of the N … carry one)". So a new such `[[property]]` arrives with its key: two-sided, `dual = "<its time-reversal lemma>"`; one-sided, `dual = { introduces = "<two-sided id>", lemma = "<builder, iff or the two-sided node's own definition>" }` (kb/0336). A geometry node takes none; a ladder with no key at all stays valid. Keyed means some property has a `dual` key of any value, even a refused one. The rule is a schema fault: a keyless node stops the contradiction checks from running, so a keeper who drops a key to see whether a contradiction goes away sees only the coverage violation. In tests/test_programme.py a fixture about one key keys every other node with `all_keyed(**keys)` (None leaves a node keyless); a breakage that must delete a key line uses breakages.py's `EDIT_BREAKAGES` and `drop_key(text, pid)`, which asserts that only that key changed.
