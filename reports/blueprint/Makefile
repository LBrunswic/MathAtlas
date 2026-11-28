# The ETT programme's blueprint site: regenerate index.html from the programme's files.
#
#   make           build.py over programme/ladder.toml, programme/roadmap.toml, every
#                  papers/*/certificate/binder.toml and the ledgers; writes index.html. Runs no Lean.
#   make check     the build, then a second build to a temporary file compared byte for byte, then
#                  `agree` (the page's ladder line is the last line `tools/ladder.py check` prints,
#                  character for character), then `agree-binders` (agree_binders.py: each binder's
#                  violations on the page are `tools/binder.py check SLUG`'s, as multisets, its exit
#                  status agrees, and the page shows as many binders as the tool reads), then the
#                  headless smoke test (smoke.cjs: Chromium through the Playwright in the npx cache;
#                  it fails on any page error and on any
#                  click that does not open its panel, among them every drawn segment of every
#                  implication, on its line and 4 px beside it, every ∧ junction, a transfer, a
#                  counterexample with a conjunctive `from`, a pair implied through a [[fact]], a pair
#                  refuted only by a counterexample read backwards, a counterexample's backward reading,
#                  a conditional transfer, an edge hypothesis's panel (its consequences and binder rows),
#                  every property's time-reversal line (its `dual` key, never an extra), a one-sided
#                  node's introduction link and back, and a binder row's edge id; a case the ladder
#                  lacks passes saying so). Needs the network for the CDN libraries.
#   make smoke     the smoke test alone, on the current index.html. SHOTS=DIR keeps screenshots;
#                  SMOKE_REQUIRE="fact backward reads-back conditional edge-cons dual dual-intro" fails on a
#                  case the page lacks
#                  (for a trial page: python3 build.py --ladder L --out F, then node smoke.cjs F).
#
# The inputs are many files across the repository (and lean-causal's sources, read for locations),
# so the page is rebuilt every time rather than tracked by make.
SHELL := /bin/bash
.SHELLFLAGS := -o pipefail -c
PLAYWRIGHT ?= $(firstword $(wildcard $(HOME)/.npm/_npx/*/node_modules/playwright))
SHOTS ?=
SMOKE_REQUIRE ?=

.PHONY: all index.html check twice agree agree-binders smoke
all: index.html

index.html:
	python3 build.py

twice: index.html
	t=$$(mktemp --suffix=.html); trap 'rm -f "$$t"' EXIT; \
	python3 build.py --out "$$t" > /dev/null; \
	cmp index.html "$$t"; \
	echo "blueprint: two builds, same bytes (sha256 $$(sha256sum index.html | cut -c1-16), $$(wc -c < index.html) bytes)"

agree: index.html
	want=$$(python3 ../../tools/ladder.py check 2>&1 | tail -n 1 || true); \
	got=$$(python3 -c 'import json; s = open("index.html", encoding="utf-8").read(); i = s.index("const DATA = ") + len("const DATA = "); print(json.JSONDecoder().raw_decode(s[i:])[0]["ladder"]["line"])'); \
	if [ "$$want" = "$$got" ]; then echo "blueprint: the page's ladder line is tools/ladder.py check's: $$got"; \
	else echo "blueprint: the page says: $$got"; echo "blueprint: tools/ladder.py check says: $$want"; exit 1; fi

agree-binders: index.html
	python3 -B agree_binders.py index.html

smoke:
	@test -n "$(PLAYWRIGHT)" || { echo "blueprint: no Playwright under ~/.npm/_npx (set PLAYWRIGHT=...)"; exit 1; }
	PLAYWRIGHT="$(PLAYWRIGHT)" SHOTS="$(SHOTS)" SMOKE_REQUIRE="$(SMOKE_REQUIRE)" node smoke.cjs index.html

check: twice agree agree-binders smoke
