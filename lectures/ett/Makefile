# The ETT lecture notes. `make` builds notes.pdf; `make check` runs the gate and builds.
SHELL := /bin/bash
.SHELLFLAGS := -o pipefail -c
.PHONY: all check clean
all: notes.pdf
notes.pdf: $(wildcard *.tex) ../style/lectures.sty
	TEXINPUTS=.:../style: latexmk -pdf -interaction=nonstopmode -halt-on-error notes.tex > build.out 2>&1 || { grep -n -A4 '^!' build.out | head -40; exit 1; }
	@! grep -E 'undefined|multiply defined' notes.log
check:
	python3 ../../tools/lecture.py check .
	$(MAKE) notes.pdf
clean:
	latexmk -C
