#!/usr/bin/env bash
# Nine breakages, each must make `ledger.py check` fail (exit non-zero only if all do):
#  1. removing one \label leaves an unlabeled statement;
#  2. a curated decl carrying prose ("(related, …) Causal.foo") is not a Lean name
#     (T-ett-curation-decls: such a decl was found by its last component and passed);
#  3. a configured proof macro that opens no proof (T-barbot-proof-macros: a misspelled macro
#     would silently drop every proof and edge of the paper).
#  4. a proof title that \ref's no statement (T-texgraph-proof-titles: such a proof falls back to the
#     most recent statement without a proof, silently the wrong row).
#  5. a curated decl moved into another namespace, with the same last component (T-ledger-decl-
#     fullname: decl_line matched the last component only, so BTZAxioms.K_neq_I passed against
#     E0.K_neq_I).
#  6. a strict Lean file attached to a row that no declaration marks (extra_lean_files, no override):
#     the build calls the row closed, and nothing proves it (bbsthm:thierry, 2026-12-23).
#  7. a closed row whose blocked_on says what is missing.
#  8. a curated decl that no listed file declares and two files of the Lean root do: the tool finds
#     files by itself (T-tool-ledger-decl-files) and must not choose between them.
#  9. a closed row whose decl is found, unlisted, only in the scaffold library. On the way: a row with
#     no mark whose decl is found in a strict file must stay stated none, proved none.
set -u
T=$(mktemp -d); cp -r "$LEANARTICLES_HUB/papers/syracuse" "$T/paper"; chmod -R u+w "$T/paper"
python3 - "$T/paper/legacy/labeled/syracuse.tex" <<'PY'
import re, sys
p = sys.argv[1]; s = open(p, encoding="utf-8").read()
m = re.search(r"\\label\{theo:[^}]*\}", s); assert m, "no theorem label to remove"
open(p, "w", encoding="utf-8").write(s[:m.start()] + s[m.end():])
PY
python3 "$LEANARTICLES_HUB/tools/ledger.py" -c "$T/paper/ledger/ledger.toml" check; s1=$?
rm -rf "$T"

T=$(mktemp -d); cp -r "$LEANARTICLES_HUB/papers/ett" "$T/paper"; chmod -R u+w "$T/paper"
python3 - "$T/paper/ledger/ledger.toml" "$LEANARTICLES_HUB/lean-causal" <<'PY'
import re, sys
p, root = sys.argv[1], sys.argv[2]; s = open(p, encoding="utf-8").read()
t = re.sub(r'(\[lean\][^\[]*?\nroot = )"[^"]*"', lambda m: m.group(1) + '"' + root + '"', s, count=1, flags=re.S)
assert t != s, "no [lean] root to repoint"; open(p, "w", encoding="utf-8").write(t)
PY
python3 "$LEANARTICLES_HUB/tools/ledger.py" -c "$T/paper/ledger/ledger.toml" build >/dev/null || { rm -rf "$T"; exit 0; }
python3 - "$T/paper/ledger/ledger.json" <<'PY'
import json, sys
p = sys.argv[1]; L = json.load(open(p, encoding="utf-8"))
s = next(s for s in L["statements"] if s.get("decls"))
s["decls"][0] = "(related, a prose prefix) " + s["decls"][0]
json.dump(L, open(p, "w", encoding="utf-8"), ensure_ascii=False, indent=1)
PY
python3 "$LEANARTICLES_HUB/tools/ledger.py" -c "$T/paper/ledger/ledger.toml" check; s2=$?
rm -rf "$T"
T=$(mktemp -d); cp -r "$LEANARTICLES_HUB/papers/barbot" "$T/paper"; chmod -R u+w "$T/paper"
python3 - "$T/paper/ledger/ledger.toml" "$LEANARTICLES_HUB/lean-causal" <<'PY'
import re, sys
p, root = sys.argv[1], sys.argv[2]; s = open(p, encoding="utf-8").read()
t = re.sub(r'(\[lean\][^\[]*?\nroot = )"[^"]*"', lambda m: m.group(1) + '"' + root + '"', s, count=1, flags=re.S)
assert t != s, "no [lean] root to repoint"
u = t.replace('["\\\\preua", "\\\\fin"]', '["\\\\preuva", "\\\\fin"]', 1)
assert u != t, "no proof macro to misspell"; open(p, "w", encoding="utf-8").write(u)
PY
# Build first, so that only the macro rule (not drift) can make check fail.
python3 "$LEANARTICLES_HUB/tools/ledger.py" -c "$T/paper/ledger/ledger.toml" build >/dev/null || { rm -rf "$T"; exit 0; }
python3 "$LEANARTICLES_HUB/tools/ledger.py" -c "$T/paper/ledger/ledger.toml" check; s3=$?
rm -rf "$T"
T=$(mktemp -d); cp -r "$LEANARTICLES_HUB/papers/yamabe" "$T/paper"; chmod -R u+w "$T/paper"
python3 - "$T/paper/ledger/ledger.toml" "$LEANARTICLES_HUB/lean-yamabe" "$T/paper/legacy/labeled/Yamabegap.tex" <<'PY'
import re, sys
p, root, tex = sys.argv[1], sys.argv[2], sys.argv[3]; s = open(p, encoding="utf-8").read()
t = re.sub(r'(\[lean\][^\[]*?\nroot = )"[^"]*"', lambda m: m.group(1) + '"' + root + '"', s, count=1, flags=re.S)
assert t != s, "no [lean] root to repoint"; open(p, "w", encoding="utf-8").write(t)
x = open(tex, encoding="utf-8").read()
y = x.replace("[Proof of Theorem~\\ref{thm:upper-bound}]", "[Proof of Theorem~\\ref{thm:upper-bnd}]", 1)
assert y != x, "no titled proof to break"; open(tex, "w", encoding="utf-8").write(y)
PY
# Build first, so that only the proof-title rule (not drift) can make check fail.
python3 "$LEANARTICLES_HUB/tools/ledger.py" -c "$T/paper/ledger/ledger.toml" build >/dev/null || { rm -rf "$T"; exit 0; }
python3 "$LEANARTICLES_HUB/tools/ledger.py" -c "$T/paper/ledger/ledger.toml" check; s4=$?
rm -rf "$T"
T=$(mktemp -d); cp -r "$LEANARTICLES_HUB/papers/syracuse" "$T/paper"; chmod -R u+w "$T/paper"
python3 - "$T/paper/ledger/ledger.toml" "$LEANARTICLES_HUB/lean-syracuse" <<'PY'
import re, sys
p, root = sys.argv[1], sys.argv[2]; s = open(p, encoding="utf-8").read()
t = re.sub(r'(\[lean\][^\[]*?\nroot = )"[^"]*"', lambda m: m.group(1) + '"' + root + '"', s, count=1, flags=re.S)
assert t != s, "no [lean] root to repoint"; open(p, "w", encoding="utf-8").write(t)
PY
# Build first, so that only the full-name rule (not drift) can make check fail.
python3 "$LEANARTICLES_HUB/tools/ledger.py" -c "$T/paper/ledger/ledger.toml" build >/dev/null || { rm -rf "$T"; exit 0; }
python3 - "$T/paper/ledger/ledger.json" <<'PY'
import json, sys
p = sys.argv[1]; L = json.load(open(p, encoding="utf-8"))
s = next(s for s in L["statements"] if any(d.count(".") >= 1 for d in s.get("decls", [])))
i = next(i for i, d in enumerate(s["decls"]) if d.count(".") >= 1)
head, last = s["decls"][i].rsplit(".", 1)
s["decls"][i] = head + ".MovedByFixture." + last
json.dump(L, open(p, "w", encoding="utf-8"), ensure_ascii=False, indent=1)
PY
python3 "$LEANARTICLES_HUB/tools/ledger.py" -c "$T/paper/ledger/ledger.toml" check; s5=$?
rm -rf "$T"
T=$(mktemp -d); cp -r "$LEANARTICLES_HUB/papers/syracuse" "$T/paper"; chmod -R u+w "$T/paper"
python3 - "$T/paper/ledger/ledger.toml" "$LEANARTICLES_HUB/lean-syracuse" <<'PY'
import re, sys
p, root = sys.argv[1], sys.argv[2]; s = open(p, encoding="utf-8").read()
t = re.sub(r'(\[lean\][^\[]*?\nroot = )"[^"]*"', lambda m: m.group(1) + '"' + root + '"', s, count=1, flags=re.S)
assert t != s, "no [lean] root to repoint"; open(p, "w", encoding="utf-8").write(t)
PY
python3 "$LEANARTICLES_HUB/tools/ledger.py" -c "$T/paper/ledger/ledger.toml" build >/dev/null || { rm -rf "$T"; exit 0; }
python3 - "$T/paper/ledger/ledger.json" <<'PY' || { rm -rf "$T"; exit 0; }
import json, sys
p = sys.argv[1]; L = json.load(open(p, encoding="utf-8")); S = L["statements"]
strict = next(s for s in S if s["lean_proved"] == "closed" and s["lean_files"])["lean_files"][0]
bare = next(s for s in S if not s["lean_files"] and s["lean_proved"] == "none")
bare["extra_lean_files"] = [strict]
json.dump(L, open(p, "w", encoding="utf-8"), ensure_ascii=False, indent=1)
PY
# Build after the edit, so that only the rule on closed rows (not drift) can make check fail.
python3 "$LEANARTICLES_HUB/tools/ledger.py" -c "$T/paper/ledger/ledger.toml" build >/dev/null || { rm -rf "$T"; exit 0; }
python3 "$LEANARTICLES_HUB/tools/ledger.py" -c "$T/paper/ledger/ledger.toml" check; s6=$?
rm -rf "$T"
T=$(mktemp -d); cp -r "$LEANARTICLES_HUB/papers/syracuse" "$T/paper"; chmod -R u+w "$T/paper"
python3 - "$T/paper/ledger/ledger.toml" "$LEANARTICLES_HUB/lean-syracuse" <<'PY'
import re, sys
p, root = sys.argv[1], sys.argv[2]; s = open(p, encoding="utf-8").read()
t = re.sub(r'(\[lean\][^\[]*?\nroot = )"[^"]*"', lambda m: m.group(1) + '"' + root + '"', s, count=1, flags=re.S)
assert t != s, "no [lean] root to repoint"; open(p, "w", encoding="utf-8").write(t)
PY
python3 "$LEANARTICLES_HUB/tools/ledger.py" -c "$T/paper/ledger/ledger.toml" build >/dev/null || { rm -rf "$T"; exit 0; }
python3 - "$T/paper/ledger/ledger.json" <<'PY' || { rm -rf "$T"; exit 0; }
import json, sys
p = sys.argv[1]; L = json.load(open(p, encoding="utf-8")); S = L["statements"]
s = next(s for s in S if s["lean_proved"] == "closed")
s["blocked_on"] = "a blocker added by the fixture"
json.dump(L, open(p, "w", encoding="utf-8"), ensure_ascii=False, indent=1)
PY
# Build after the edit, so that only the rule on closed rows (not drift) can make check fail.
python3 "$LEANARTICLES_HUB/tools/ledger.py" -c "$T/paper/ledger/ledger.toml" build >/dev/null || { rm -rf "$T"; exit 0; }
python3 "$LEANARTICLES_HUB/tools/ledger.py" -c "$T/paper/ledger/ledger.toml" check; s7=$?
rm -rf "$T"
# 8 and 9 add Lean files, so they read a copy of the sources of lean-syracuse.
found_case() {  # $1: ambiguous | scaffold; exit status 1 only if check fails for the reason expected
  local T want rc; T=$(mktemp -d); cp -r "$LEANARTICLES_HUB/papers/syracuse" "$T/paper"; chmod -R u+w "$T/paper"
  mkdir -p "$T/lean/scaffold"
  cp -r "$LEANARTICLES_HUB/lean-syracuse/Syracuse" "$T/lean/"
  cp -r "$LEANARTICLES_HUB/lean-syracuse/scaffold/SyracuseScaffold" "$T/lean/scaffold/"
  chmod -R u+w "$T/lean"
  python3 - "$T/paper/ledger/ledger.toml" "$T/lean" <<'PY' || { rm -rf "$T"; return 0; }
import os, re, sys
p, root = sys.argv[1], sys.argv[2]; s = open(p, encoding="utf-8").read()
t = re.sub(r'(\[lean\][^\[]*?\nroot = )"[^"]*"', lambda m: m.group(1) + '"' + root + '"', s, count=1, flags=re.S)
assert t != s, "no [lean] root to repoint"; open(p, "w", encoding="utf-8").write(t)
for f, names in (("Syracuse/FixtureOne.lean", ("once", "twice")), ("Syracuse/FixtureTwo.lean", ("twice",)),
                 ("scaffold/SyracuseScaffold/FixtureS.lean", ("scaffolded",))):
    open(os.path.join(root, f), "w", encoding="utf-8").write(
        "namespace LedgerFixture\n%send LedgerFixture\n"
        % "".join("theorem %s : True := trivial\n" % n for n in names))
PY
  python3 "$LEANARTICLES_HUB/tools/ledger.py" -c "$T/paper/ledger/ledger.toml" build >/dev/null || { rm -rf "$T"; return 0; }
  python3 - "$T/paper/ledger/ledger.json" "$1" <<'PY' || { rm -rf "$T"; return 0; }
import json, sys
p = sys.argv[1]; L = json.load(open(p, encoding="utf-8")); S = L["statements"]
bare = next(s for s in S if not s["lean_files"] and s["lean_proved"] == "none")
if sys.argv[2] == "ambiguous":
    bare["decls"] = ["LedgerFixture.twice"]
else:
    bare["decls"] = ["LedgerFixture.once"]
    next(s for s in S if s["lean_proved"] == "closed")["decls"].append("LedgerFixture.scaffolded")
json.dump(L, open(p, "w", encoding="utf-8"), ensure_ascii=False, indent=1)
PY
  # Build after the edit, so that drift is not what makes check fail.
  python3 "$LEANARTICLES_HUB/tools/ledger.py" -c "$T/paper/ledger/ledger.toml" build >/dev/null || { rm -rf "$T"; return 0; }
  if [ "$1" = ambiguous ]; then want="LedgerFixture.twice is ambiguous"
  else
    want="closed, but its declaration LedgerFixture.scaffolded was found in the scaffold file"
    python3 - "$T/paper/ledger/ledger.json" <<'PY' || { rm -rf "$T"; return 0; }
import json, sys
S = json.load(open(sys.argv[1], encoding="utf-8"))["statements"]
s = next(s for s in S if s["decls"] == ["LedgerFixture.once"])
assert s["lean_files"] == ["Syracuse/FixtureOne.lean"], s["lean_files"]
assert (s["lean_stated"], s["lean_proved"]) == ("none", "none"), "a found file moved a status"
PY
  fi
  python3 "$LEANARTICLES_HUB/tools/ledger.py" -c "$T/paper/ledger/ledger.toml" check > "$T/out"; rc=$?
  cat "$T/out"; grep -qF "$want" "$T/out" || rc=0
  rm -rf "$T"; return $rc
}
found_case ambiguous; s8=$?
found_case scaffold; s9=$?
[ "$s1" -ne 0 ] && [ "$s2" -ne 0 ] && [ "$s3" -ne 0 ] && [ "$s4" -ne 0 ] && [ "$s5" -ne 0 ] && [ "$s6" -ne 0 ] && \
  [ "$s7" -ne 0 ] && [ "$s8" -ne 0 ] && [ "$s9" -ne 0 ] && exit 1
exit 0
