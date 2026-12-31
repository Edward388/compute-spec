#!/bin/bash
# usage: test_c.sh ANSWER.c FOLDER_WITH_unit.h     (the C file must have been written by generate/Print.lean). About a minute on 16 cores.
set -euo pipefail; A=$(realpath "$1"); U=$(realpath "$2"); H=$(cd "$(dirname "$0")"; pwd); D=$(mktemp -d); trap 'rm -rf "${D:?}"' EXIT; cd "$D"; mkdir right; cp "$A" right/answer.c
sha256sum "$A" "$H/test_c.c" "$U/unit.h"; gcc --version | head -1; bad=0
# which file did the compiler really read? Asked from gcc itself; its hash is printed, and it has to be the file of this folder
used() { local r; r=$(gcc -std=gnu11 -M -DANSWER="\"$D/$1/answer.c\"" -I"$U" "$H/test_c.c" | tr -s ' \\' '\n\n' | grep '/answer\.c$'); [ "$r" = "$D/$1/answer.c" ] && echo "READ by gcc for $1: $(sha256sum "$r" | cut -c1-16)" || { echo "FAILED: for $1 gcc read: $r"; exit 1; }; }
build() { used "$1"; gcc -std=gnu11 -O3 -w -DANSWER="\"$D/$1/answer.c\"" -I"$U" -o "$1/t" "$H/test_c.c"; }
build right
SAN="-fsanitize=undefined,bounds-strict -fsanitize-undefined-trap-on-error"
printf '#include <stdint.h>\n#include <stdlib.h>\nint main(int n, char **a) { uint64_t w[18] = {0}, k = strtoull(a[2], 0, 10); w[n & 7] = n; uint64_t r = a[1][0] == 115 ? (uint64_t)n << k : w[k]; return r == 12345; }\n' > try.c; gcc -std=gnu11 -O1 -w $SAN -o try try.c
./try s 63 && ./try b 17 && ! bash -c "./try s 64" 2>/dev/null && ! bash -c "./try b 18" 2>/dev/null && echo "the checker stops at a shift by 64 and at place 18 of 18" || { echo "FAILED: the checker does not work"; exit 1; }
gcc -std=gnu11 -O1 -g -w -fsanitize=undefined,bounds-strict -fsanitize-undefined-trap-on-error -DANSWER="\"$D/right/answer.c\"" -I"$U" -o right/san "$H/test_c.c"
gcc -std=c11 -pedantic -O2 -Wall -Wextra -Werror -c -o /dev/null right/answer.c && echo "no warning (-Wall -Wextra)"
for i in $(seq 8); do python3 -I "$H/cases.py" 10000 $((500 + i)) > c$i & done; wait
for i in $(seq 8); do ./right/t file c$i > f$i & ./right/t random 2500000 $i > r$i & done; ./right/san file c1 > s1 2>&1 & ./right/san random 100000 99 > s2 2>&1 & wait
cat f? r? s1 s2
sumup() { cat $1 | awk '{n += $3; d += $5} END {print n+0, d+0}'; }
check() { [ "$2" = "$3 0" ] && echo "PASSED $1: compared $3 of $3, different 0" || { echo "FAILED $1: got $2, expected $3 0"; bad=1; }; }
check "exact fractions" "$(sumup 'f?')" 80000; check "today's exact routine" "$(sumup 'r?')" 20000000; check "with the checker for undefined behaviour" "$(sumup 's1 s2')" 110000
# spoilt on purpose: every one must show a difference
i=0; while IFS='~' read -r name from to; do i=$((i + 1)); mkdir b$i; python3 - "$from" "$to" b$i/answer.c <<'P'
import sys; a, b, o = sys.argv[1:]; t = open('right/answer.c').read(); assert a in t, 'not in the text: ' + a; open(o, 'w').write(t.replace(a, b, 1))
P
  build b$i; n=$(./b$i/t file c1 | awk '{print $5}' || true); [ "${n:-0}" -gt 0 ] && echo "NOTICED spoilt $i ($name): $n of 10000 different" || { echo "NOT NOTICED spoilt $i ($name)"; bad=1; }; done <<'L'
place of the product one too low~- 2ull~- 3ull
the leading one is missing for one operand~v[2] != 0ull ? 128ull~v[2] != 0ull ? 0ull
sign from one operand only~v[0] ^ v[1]~v[0] ^ v[0]
a tie always goes up~v[28] & 1ull~1ull & 1ull
infinity not limited~? v[30] : 32640ull~? v[30] : 32641ull
NaN not seen~v[10] = ( v[10]~v[10] = ( 0ull
the bits below the cut are forgotten~v[23] = ( v[23] | v[22] )~v[23] = v[23]
L
[ $i = 7 ] || bad=1; ./right/t speed; [ $bad = 0 ] && echo "ALL PASSED" || { echo "FAILED"; exit 1; }
