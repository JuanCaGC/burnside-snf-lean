# Build the write-up.  Needs latexmk and a LaTeX distribution (texlive-latex-base/recommended/extra).
#   make        -> writeup.pdf
#   make clean  -> remove intermediate files (keeps the PDF)
#   make distclean -> remove everything generated
all: writeup.pdf

writeup.pdf: writeup.tex
	latexmk -pdf -interaction=nonstopmode -halt-on-error writeup.tex

clean:
	latexmk -c writeup.tex

distclean:
	latexmk -C writeup.tex

.PHONY: all clean distclean
