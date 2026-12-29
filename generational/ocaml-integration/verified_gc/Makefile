# Build libvergc_gen.a from the verified generational GC + bridge
#
# Extracted (verified) sources live in ../../snapshot/ (relative to
# this Makefile's real location) and are used directly via VPATH.

CC      ?= gcc

# Resolve the real directory of this Makefile (works through symlinks)
MAKEFILE_DIR := $(dir $(realpath $(firstword $(MAKEFILE_LIST))))
SNAPSHOT := $(MAKEFILE_DIR)../../snapshot

# With plain -flto, GCC warns at every link that splits the program into more
# than one part ("using serial compilation of N LTRANS jobs"), and ocamltest
# fails a test whose ocamlopt prints anything.  -flto=auto links the parts in
# parallel, without the warning; older clangs reject it and get -flto.
LTO := $(shell $(CC) -flto=auto -S -o /dev/null -x c /dev/null 2>/dev/null \
         && echo -flto=auto || echo -flto)

CFLAGS  ?= -O2 $(LTO) -Wall -Wextra -Wno-unused-parameter -Wno-unused-variable
CFLAGS  += -include $(SNAPSHOT)/compat.h
CFLAGS  += -I$(SNAPSHOT) -I$(SNAPSHOT)/internal \
           -I$(SNAPSHOT)/krmllib -I$(SNAPSHOT)/krmllib/krml -I$(SNAPSHOT)/krmllib/krml/internal
# Allow access to OCaml runtime internals (for alloc_gen.c)
CFLAGS  += -I.. -I../ocaml-4.14-verified-gen/runtime -I../ocaml-4.14-verified-gen
# None of the runtime headers alloc_gen.c includes depend on TARGET_*, so
# NATIVE_CODE is the only flag the native build needs.
NATIVE_CFLAGS  = $(CFLAGS) -DNATIVE_CODE

# VPATH lets make find .c files in the snapshot directory
VPATH = $(SNAPSHOT)

# GC_Gen_Impl_hooked.c is the snapshot's GC_Gen_Impl.c with `allocate`
# renamed and a dispatcher in its place, which sends a promotion to the page
# allocator only while akhil's minor_collect runs on the pages heap
# (VERGC_ALLOC=pages with VERGC_MINOR=akhil or compare: TEST ONLY,
# unverified); otherwise it is first-fit's `allocate`.  The snapshot itself
# is unchanged (pages/hook_allocate.py).  ff_bridge.o: VERGC_FF=1.
OBJECTS = GC_Gen_Impl_hooked.o GC_Gen_Base_GC_Spec_GC_Lib_Header_GC_Lib_Address.o \
          krmlinit.o compat.o alloc_gen.o ff_bridge.o
NATIVE_OBJECTS = $(OBJECTS:.o=.n.o)

GC_Gen_Impl_hooked.c: $(SNAPSHOT)/GC_Gen_Impl.c $(MAKEFILE_DIR)pages/hook_allocate.py
	python3 $(MAKEFILE_DIR)pages/hook_allocate.py $< $@

all: libvergc_gen.a libvergc_gen_native.a

alloc_gen.o alloc_gen.n.o ff_bridge.o ff_bridge.n.o: ff_bridge.h

%.o: %.c
	$(CC) $(CFLAGS) -c $< -o $@

%.n.o: %.c
	$(CC) $(NATIVE_CFLAGS) -c $< -o $@

libvergc_gen.a: $(OBJECTS)
	$(AR) rcs $@ $^

libvergc_gen_native.a: $(NATIVE_OBJECTS)
	$(AR) rcs $@ $^

clean:
	rm -f *.o *.a GC_Gen_Impl_hooked.c

.PHONY: all clean
