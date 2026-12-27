#!/usr/bin/env bash
# Run the native CI targets with GCC and annotate the two reviewed
# diagnostics. Any change in location or variable requires a fresh review.
set -euo pipefail
export LC_ALL=C
make -C interpreter "$@" CFLAGS="-O2 -Werror -Wno-error=array-bounds -Wno-error=maybe-uninitialized" 2>&1 |
awk '
    { print; fflush() }
    /warning: / {
        # The first descriptor is checked for field >= 16 before the
        # second pass can use a zero length to alias the previous body.
        # In point_double, minus initializes all f->limbs words read by mul.
        if ($0 ~ /^packed.h:60:45: warning: array subscript 4294967295 .*DequeRoutine\[3\]/ ||
            $0 ~ /^explicit_curve.c:245:5: warning: .y. may be used uninitialized /) {
            split($1, loc, ":")
            print "::warning file=interpreter/" loc[1] ",line=" loc[2] "::" $0
        } else {
            unexpected = 1
        }
    }
    END { exit unexpected }
'
