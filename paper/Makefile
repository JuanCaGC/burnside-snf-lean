# Build the write-up.  Uses tectonic if installed (it fetches the LaTeX packages it needs), else latexmk with a LaTeX
# distribution (texlive-latex-base/recommended/extra).  Run from this directory (`make`) or from the root (`make -C paper`).
#   make        -> writeup.pdf   (fails if neither tectonic nor latexmk is installed: no PDF is claimed without one)
#   make check  -> no TeX needed: braces/environments/refs/cites + every cited Lean name exists (grep-level)
#   make clean  -> remove intermediate files (keeps the PDF)
#   make distclean -> remove everything generated
# The checks are heuristics run from the repository root; they do not replace compiling.
all: check
	@if command -v tectonic >/dev/null 2>&1; then tectonic writeup.tex; \
	elif command -v latexmk >/dev/null 2>&1; then latexmk -pdf -interaction=nonstopmode -halt-on-error writeup.tex; \
	else echo "neither tectonic nor latexmk found: only the sanity checks ran; writeup.pdf was NOT built"; exit 1; fi
	@test -s writeup.pdf && echo "built paper/writeup.pdf"

check:
	cd .. && python3 -I scripts/check_tex_syntax.py paper/writeup.tex
	cd .. && python3 -I scripts/check_tex_names.py paper/writeup.tex

clean:
	rm -f writeup.aux writeup.log writeup.out writeup.toc writeup.fls writeup.fdb_latexmk

distclean: clean
	rm -f writeup.pdf

.PHONY: all check clean distclean
