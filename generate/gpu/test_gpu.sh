#!/bin/bash
# usage: test_gpu.sh cuda|hip [compile]     in a folder with answer.cu, answer.hip (the chip card), small/ (blocks of 7 threads, at most 13 in a launch: the loop must split),
# test_gpu.cpp, ref.c; cases.py and unit.h here or at their places in the public repository.   compile: only compiles, for a machine without a card. Ends with GPU ALL PASSED or fails.
set -euo pipefail; D=$(cd "$(dirname "$0")"; pwd); cd "$D"; CASES=cases.py; U=.; [ -f cases.py ] || CASES=../cases.py; [ -f unit.h ] || U=../../pytorch; M=$1; E=$([ $M = cuda ] && echo cu || echo hip); bad=0; T=$(mktemp -d "$D/run.XXXX"); trap 'rm -rf "${T:?}"' EXIT
sha256sum answer.$E small/answer.$E test_gpu.cpp ref.c $U/unit.h | cut -c1-90
C=$(command -v gcc || command -v clang || echo /opt/rocm/llvm/bin/clang); $C -std=gnu11 -O3 -w -c -I. -I$U -o "$T/ref.o" ref.c; echo "the reference on the CPU: compiled by $($C --version | head -1)"
cc() {      # printed file, program
  if [ $M = cuda ]; then "${NVCC:-nvcc}" -x cu -std=c++17 -O3 -w -Xcompiler -fopenmp -I. -I$U -DANSWER="\"$1\"" -o "$2" test_gpu.cpp -Xlinker "$T/ref.o"; else "${HIPCC:-hipcc}" -x hip --offload-arch=${ARCH:-gfx942} -std=c++17 -O3 -w -fopenmp -I. -I$U -DANSWER="\"$1\"" -o "$2" test_gpu.cpp -Xlinker "$T/ref.o"; fi; echo "COMPILED $M $(sha256sum "$1" | cut -c1-16) $(basename "$(dirname "$1")")"; }
cc "$D/answer.$E" "$T/right" & cc "$D/small/answer.$E" "$T/small" & wait; [ -x "$T/right" ] && [ -x "$T/small" ] || { echo "FAILED: not compiled"; exit 1; }
# spoilt on purpose, in the file with the small card
i=0; mkdir "$T/b"; while IFS='~' read -r name from to; do i=$((i + 1)); mkdir "$T/b/$i"; echo "$name" > "$T/b/$i/name"
  python3 - "$from" "$to" small/answer.$E "$T/b/$i/answer.$E" <<'P'
import sys; a, b, s, o = sys.argv[1:]; t = open(s).read(); assert t.count(a) >= 1, 'not in the text: ' + a; open(o, 'w').write(t.replace(a, b, 1))
P
done <<'L'
every launch starts at place 0~W i = ( first +~W i = ( rows * 0 +
the loop leaves a gap~first += 91ull~first += 98ull
the last, incomplete block is forgotten~!= 0 ? 1 : 0~!= 0 && left < 7ull ? 1 : 0
too few blocks in a launch~? blocks : 13ull~? blocks : 12ull
row and column exchanged~( i / cols )~( i / rows )
one place past the end~if ( i < ( rows * cols ) )~if ( i < ( rows * cols ) + 1 )
the number of the thread is not used~+ (W)threadIdx.x~+ (W)0
a launch with 0 blocks, the card refuses it~!= 0 ? 1 : 0~!= 0 ? 0 : 0
a tie always goes up~v[28] & 1ull~1ull & 1ull
the bits below the cut are forgotten~v[23] = ( v[23] | v[22] )~v[23] = v[23]
L
[ $i = 10 ] || { echo "FAILED: $i spoilt files, expected 10"; exit 1; }
for k in $(seq 10); do cc "$T/b/$k/answer.$E" "$T/b/$k/t" > /dev/null & done; wait; n=$(ls "$T"/b/*/t | wc -l); echo "COMPILED spoilt files $n of 10"; [ $n = 10 ]
[ "${2:-}" = compile ] && { echo "GPU COMPILE PASSED, nothing was run"; exit 0; }
for k in 1 2 3 4; do python3 -I $CASES 10000 $((600 + k)) > "$T/c$k" & done; wait
run() { local want=$1; shift; local o; o=$("$@") || true; echo "$o"; echo "$o" | grep -q "compared $want different 0 .* never written 0 | touched past the end 0 " || { echo "FAILED: expected $want compared, 0 different"; bad=1; }; }
for k in 1 2 3 4; do run 10000 "$T/right" file "$T/c$k"; done; run 10000 "$T/small" file "$T/c1"
for p in right small; do o=$("$T/$p" random 1000 11) || bad=1; echo "$p: $o"; echo "$o" | grep -q "different 0 | matrices 1000 | never written 0 | touched past the end 0 " || bad=1; echo "$o" | awk '{exit !($3 > 5000000)}' || { echo "FAILED: too little compared"; bad=1; }; done
run 2160900000 "$T/right" large 49000 44100      # more than one launch of the chip card: 128 x (2^24 - 1) = 2,147,483,520 places
# more than 2^32 places in one matrix (17 GB on the card): the printed loop splits it; and the same file with the limit of the chip card taken away, one launch of more than 2^32 threads. The second one has to be noticed.
if [ "${BIG:-}" = 1 ]; then run 4300800000 "$T/right" large 65536 65625; mkdir "$T/u"; python3 - answer.$E "$T/u/answer.$E" <<'P'
import sys; t = open(sys.argv[1]).read(); assert t.count('2147483520ull') == 1 and t.count('16777215ull') == 2; open(sys.argv[2], 'w').write(t.replace('2147483520ull', str(2 ** 33) + 'ull').replace('16777215ull', str(2 ** 26) + 'ull'))
P
  cc "$T/u/answer.$E" "$T/u/t"; want=$((4300800000 - 4294967296)); echo "EXPECTED before it is run, if the card counts threads in 32 bits: WRITTEN $want of 4300800000 places, no error"
  o=$("$T/u/t" large 65536 65625) && r=0 || r=$?; echo "$o" | sed 's/^/  without splitting: /'; got=$(echo "$o" | sed -n 's/^WRITTEN \([0-9]*\) of.*/\1/p'); echo "WRITTEN without splitting: expected $want, found ${got:-none}: $([ "$got" = $want ] && echo "as expected" || echo "OTHER THAN EXPECTED")"
  if [ $r = 1 ] && echo "$o" | grep -q "^large compared 4300800000 different [1-9]"; then echo "WITHOUT SPLITTING noticed by comparing, no error from the card"; elif [ $r = 4 ]; then echo "WITHOUT SPLITTING shown by an error"; elif [ $r = 0 ] && [ $M = cuda ]; then echo "WITHOUT SPLITTING right on this card: it has no such limit"; else echo "WITHOUT SPLITTING NOT NOTICED: exit $r"; bad=1; fi; fi
# nine are wrong without any error: places that differ have to be counted. One (0 blocks) is refused by the card: the program has to stop and say so. Two different things, never exchanged.
silent=0; loud=0
for k in $(seq 10); do nm=$(cat "$T/b/$k/name"); o=$("$T/b/$k/t" random 60 5) && r=0 || r=$?; c=$(echo "$o" | grep -oE "(different|never written|past the end) [0-9]+" | awk '{s += $NF} END {print s+0}' || true)
  first=$(echo "$o" | grep -m1 "^FIRST DIFFERENT" || echo "no place inside the matrix differs"); last=$(echo "$o" | tail -1 | cut -d"|" -f1,3,4)      # kept for every spoilt file: the first other place with both values, how many differ, how many were never written
  if [[ $nm == *"0 blocks"* ]]; then if [ "$r" = 4 ] && [[ $last == "LAUNCH REFUSED"* ]]; then loud=$((loud + 1)); echo "SHOWN BY AN ERROR spoilt $k ($nm): $last | before that: $first"; else bad=1; echo "NOT NOTICED spoilt $k ($nm): exit $r, $o"; fi
  elif [ "$r" = 1 ] && [ "$c" -gt 0 ]; then silent=$((silent + 1)); echo "NOTICED BY COMPARING spoilt $k ($nm): $last | $first"; else bad=1; echo "NOT NOTICED spoilt $k ($nm): exit $r, $o"; fi; done
echo "SPOILT noticed by comparing $silent of 9, shown by an error $loud of 1"; [ "$silent $loud" = "9 1" ] || bad=1
[ $bad = 0 ] && echo "GPU ALL PASSED" || { echo "GPU FAILED"; exit 1; }
