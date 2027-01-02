# The course on spacetimes with particles. `make` builds notes.pdf; `make check` runs the gate and builds.
# The references to the first course (\Iref) are read in ../ett/notes.aux.
SHELL := /bin/bash
.SHELLFLAGS := -o pipefail -c
.PHONY: all check clean
all: notes.pdf
../ett/notes.aux:
	$(MAKE) -C ../ett notes.pdf
notes.pdf: $(wildcard *.tex) ../style/lectures.sty ../ett/notes.aux
	TEXINPUTS=.:../style: latexmk -pdf -interaction=nonstopmode -halt-on-error notes.tex > build.out 2>&1 || { grep -n -A4 '^!' build.out | head -40; exit 1; }
	@! grep -E 'undefined|multiply defined' notes.log
check:
	python3 ../../tools/lecture.py check .
	$(MAKE) notes.pdf
clean:
	latexmk -C
