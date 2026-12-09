ROCQ ?= rocq
SOURCES := $(wildcard *.v)
OBJECTS := $(SOURCES:.v=.vo)
.PHONY: all clean resources
all: resources Makefile.coq
	$(MAKE) -f Makefile.coq $(OBJECTS)
resources:
	$(MAKE) -C ../lib
Makefile.coq: Makefile _CoqProject $(SOURCES)
	$(ROCQ) makefile -f _CoqProject $(SOURCES) -o $@
clean:
	$(MAKE) -f Makefile.coq clean
