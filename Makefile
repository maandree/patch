.POSIX:

CONFIGFILE = config.mk
include $(CONFIGFILE)

OBJ =\
	patch.o

HDR =

all: patch
$(OBJ): $(HDR)

.c.o:
	$(CC) -c -o $@ $< $(CFLAGS) $(CPPFLAGS)

patch: $(OBJ)
	$(CC) -o $@ $(OBJ) $(LDFLAGS)

install: patch
	mkdir -p -- "$(DESTDIR)$(PREFIX)/bin"
	mkdir -p -- "$(DESTDIR)$(MANPREFIX)/man1/"
	cp -- patch "$(DESTDIR)$(PREFIX)/bin/"
	cp -- patch.1 "$(DESTDIR)$(MANPREFIX)/man1/"

uninstall:
	-rm -f -- "$(DESTDIR)$(PREFIX)/bin/patch"
	-rm -f -- "$(DESTDIR)$(MANPREFIX)/man1/patch.1"

clean:
	-rm -f -- *.o *.a *.lo *.su *.so *.so.* *.gch *.gcov *.gcno *.gcda
	-rm -f -- patch

.SUFFIXES:
.SUFFIXES: .o .c

.PHONY: all install uninstall clean
