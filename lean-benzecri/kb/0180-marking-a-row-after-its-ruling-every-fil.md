# 0180 — Marking a row after its ruling: every file that names the label, and the gate on « done »

*Found 2026-12-29 by T-restate-held-curation; recorded by the master session.*

When a DEC row rules a form already proved, the mark is one line, but the sentences « NOT marked », « OQ-n is OPEN », « waits on the author » remain in the header, the checklist, the SCOPE and the doc comment of the theorem, in every file that names the label (grep the label, then « not marked » and « OPEN »). The mark must begin before character 4000 of the file (tools/ledger.py, lean_index) and the line « Provenance: » before character 8000, or the SCOPE block is no longer read. Put the mark in one file only, the one that holds the theorem of record. A closed row carries neither blocked_on nor lean_proved_override. Before a target is set done, grep blocked_on for its id in every paper: roadmap.py refuses otherwise.
