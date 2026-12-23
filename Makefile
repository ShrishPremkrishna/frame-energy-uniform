export SOURCE_DATE_EPOCH = 1797984000
export FORCE_SOURCE_DATE = 1

.PHONY: pdf
pdf:
	mkdir -p build
	cd paper && latexmk -g -pdf -halt-on-error -interaction=nonstopmode -outdir=../build uniform.tex
	cp build/uniform.pdf paper/uniform.pdf
