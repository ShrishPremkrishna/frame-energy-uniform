# Direct build against a prebuilt Mathlib, compiling only what changed.
#   make -j2 LEAN_PACKAGE_DIR=/path/to/.lake/packages
# Without a prebuilt Mathlib use `lake exe cache get && lake build`.
LEAN ?= $(shell command -v lean || echo $(HOME)/.elan/bin/lean)
OUT := .lake/direct
EMPTY :=
SPACE := $(EMPTY) $(EMPTY)
LIBS := $(subst $(SPACE),:,$(wildcard $(LEAN_PACKAGE_DIR)/*/.lake/build/lib/lean))
FLAGS := -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -Dlinter.unusedSectionVars=false $(if $(WERROR),-DwarningAsError=true)
SOURCES := $(wildcard FrameUniform/*.lean FrameEnergy/*.lean)
d = $(patsubst %,$(OUT)/FrameEnergy/%.olean,$(1))
u = $(patsubst %,$(OUT)/FrameUniform/%.olean,$(1))

all: $(SOURCES:%.lean=$(OUT)/%.olean)
$(OUT)/%.olean: %.lean
	@test -n "$(LEAN_PACKAGE_DIR)" || { echo "set LEAN_PACKAGE_DIR"; exit 1; }
	@mkdir -p $(@D)
	@LEAN_PATH="$(OUT):$(LIBS)" "$(LEAN)" "+$$(cat lean-toolchain)" $(FLAGS) -o $@ $<
	@echo "built $*"
$(call d,Rows Rank): $(call d,Statement)
$(call d,Bound): $(call d,Rows Rank)
$(call d,Main): $(call d,Bound)
$(call u,Statement): $(call d,Statement)
$(call u,Config): $(call u,Statement)
$(call u,Frobenius): $(call u,Config)
$(call u,Interface): $(call u,Config)
$(call u,Align): $(call u,Interface Frobenius)
$(call u,Polar): $(call u,Interface)
$(call u,Costs): $(call u,Interface Frobenius)
$(call u,Groups): $(call u,Costs)
$(call u,Planes): $(call u,Groups Polar)
$(call u,Select): $(call u,Planes)
$(call u,Coordinates): $(call u,Select)
$(call u,Aligned): $(call u,Coordinates)
$(call u,Eligibility): $(call u,Align Costs)
$(call u,Polynomial): $(call u,Interface)
$(call u,Rowbounds): $(call u,Costs)
$(call u,Gradient): $(call u,Costs)
$(call u,Concentration): $(call u,Costs)
$(call u,Comparison Closepair): $(call u,Gradient)
$(call u,Crossing): $(call u,Interface)
$(call u,Repeated): $(call u,Crossing) $(call d,Main)
$(call u,Taylor): $(call u,Costs)
$(call u,Leakage Inside): $(call u,Groups Taylor)
$(call u,Blocks): $(call u,Leakage Inside)
$(call u,Separation): $(call u,Concentration Comparison Closepair)
$(call u,Extra): $(call u,Align)
$(call u,Quadratic): $(call u,Extra)
$(call u,Contacts): $(call u,Quadratic)
$(call u,Missing): $(call u,Contacts)
$(call u,Entropy): $(call u,Missing)
$(call u,Rows): $(call u,Entropy)
$(call u,Extraction): $(call u,Rows)
$(call u,Main): $(call u,Extraction Aligned Eligibility Polynomial Rowbounds Separation Repeated Blocks)
$(call u,Unique): $(call u,Main)
$(call u,Audit): $(call u,Unique)
.PHONY: all
