# Build the write-up.  Needs latexmk and a LaTeX distribution (texlive-latex-base/recommended/extra).
#   make        -> writeup.pdf   (if latexmk is missing, falls back to the sanity checks below)
#   make check  -> no TeX needed: braces/environments/refs/cites + every cited Lean name exists (grep-level)
#   make clean  -> remove intermediate files (keeps the PDF)
#   make distclean -> remove everything generated
# The checks are heuristics run from the repository root; they do not replace compiling.
all: check
	@if command -v latexmk >/dev/null 2>&1; then latexmk -pdf -interaction=nonstopmode -halt-on-error writeup.tex; \
	else echo "latexmk not found: only the sanity checks ran; writeup.pdf was NOT built"; fi

check:
	cd .. && python3 -I scripts/check_tex_syntax.py paper/writeup.tex
	cd .. && python3 -I scripts/check_tex_names.py paper/writeup.tex

clean:
	latexmk -c writeup.tex

distclean:
	latexmk -C writeup.tex

.PHONY: all check clean distclean
