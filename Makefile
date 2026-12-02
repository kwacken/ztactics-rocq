all: Makefile.coq
	+$(MAKE) -f Makefile.coq all

install: Makefile.coq
	+$(MAKE) -f Makefile.coq install

clean: Makefile.coq
	+$(MAKE) -f Makefile.coq cleanall
	rm -f Makefile.coq Makefile.coq.conf

Makefile.coq: _CoqProject
	coq_makefile -f _CoqProject -o Makefile.coq

.PHONY: all install clean
