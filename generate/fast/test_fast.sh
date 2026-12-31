#!/bin/bash
# usage: test_fast.sh cuda|hip [compile]. The folder holds fast.cu, fast.hip (the chip card), small/ (at most 13 blocks in a launch), test_fast.cpp, ref.c, unit.h, cases.py, worst.py.
# Ends with FAST ALL PASSED or fails. Every count is compared with a number written here before the run.
set -euo pipefail; cd "$(dirname "$0")"; M=$1; E=$([ $M = cuda ] && echo cu || echo hip); T=$(mktemp -d); trap 'rm -rf "${T:?}"' EXIT; bad=0
sha256sum fast.$E small/fast.$E test_fast.cpp ref.c unit.h cases.py worst.py worst_expect.py expected.txt | cut -c1-90
C=$(command -v gcc || command -v clang || echo /opt/rocm/llvm/bin/clang); $C -std=gnu11 -O3 -w -c -I. -o "$T/ref.o" ref.c
JOIN=${JOIN:-}
cc() {      # printed file, program, more options
  local f=$1 o=$2; shift 2
  if [ $M = cuda ]; then "${NVCC:-nvcc}" -x cu -std=c++17 -O3 -w -fmad=${FMAD:-false} -ftz=false -prec-div=true -prec-sqrt=true -Xcompiler -fopenmp -I. -DANSWER="\"$f\"" "$@" -o "$o" test_fast.cpp -Xlinker "$T/ref.o"
  else "${HIPCC:-hipcc}" -x hip --offload-arch=${ARCH:-gfx942} -std=c++17 -O3 -w -ffp-contract=$([ "${FMAD:-false}" = true ] && echo fast || echo off) -fno-gpu-flush-denormals-to-zero -fopenmp -I. -DANSWER="\"$f\"" "$@" -o "$o" test_fast.cpp -Xlinker "$T/ref.o"; fi; }
change() { python3 - "$@" <<'P'
import sys; s, o, *r = sys.argv[1:]; t = open(s).read()
for a, b in zip(r[::2], r[1::2]):
    n = t.count(a); assert n >= 1, 'not in the text: ' + a
    t = t.replace(a, b) if b.endswith('\x01') else t.replace(a, b, 1); t = t.replace('\x01', '')
open(o, 'w').write(t)
P
}
# the same kernel that also counts how often it asks the exact function; used for counting only
change fast.$E "$T/count.$E" ': answer ( xr' ': (COUNT_IT, answer) ( xr' 'extern "C" __global__' $'__device__ unsigned long long LONGWAY = 0;\n#define COUNT_IT atomicAdd(&LONGWAY, 1ull)\nextern "C" __global__'
# how many of the 40 worst inputs come out wrong for each smaller bound stands in expected.txt, made on another machine without a card by worst_expect.py; no such number is written in this file
i=0; mkdir "$T/b"; while IFS='~' read -r name want base from to; do i=$((i + 1)); mkdir "$T/b/$i"; printf '%s\n' "$name" > "$T/b/$i/name"; echo "$want" > "$T/b/$i/want"
  change $([ $base = small ] && echo small/fast.$E || echo fast.$E) "$T/b/$i/fast.$E" "$from" "$to$([ $base = all ] && printf '\001' || true)"; done <<'L'
bound times 0.995~worst~one~FP(0x3ff028f5c28f5c29ull)~FP(0x3ff014467381d7dcull)
bound times 0.98~worst~one~FP(0x3ff028f5c28f5c29ull)~FP(0x3fefac710cb295eaull)
bound times 0.9~worst~one~FP(0x3ff028f5c28f5c29ull)~FP(0x3fed16872b020c4aull)
bound times 0.5~worst~one~FP(0x3ff028f5c28f5c29ull)~FP(0x3fe028f5c28f5c29ull)
bound times 0.1~worst~one~FP(0x3ff028f5c28f5c29ull)~FP(0x3fb9db22d0e56042ull)
bound times 0~worst~one~FP(0x3ff028f5c28f5c29ull)~FP(0x0000000000000000ull)
one thread left out: thread 5 adds nothing~wrong~one~sc[t] = c ;~sc[t] = t == 5 ? 0.0 : c ;
half of the threads left out~wrong~one~W h = 128ull~W h = 64ull
the lower end taken for both~wrong~one~v[1] = BITS(hi)~v[1] = BITS(lo)
the signs of the products kept in the second sum~wrong~one~( d + ABS(p) )~( d + p )
infinity and NaN not looked for~wrong~all~== 2047ull~== 2048ull
row and column exchanged~wrong~one~( i / cols )~( i / rows )
every launch starts at place 0~wrong~small~( first + (W)blockIdx.x )~( rows * 0 + (W)blockIdx.x )
the loop leaves a gap~wrong~small~first += 13ull~first += 14ull
too few blocks in a launch~wrong~small~? blocks : 13ull~? blocks : 12ull
one barrier left out, before the round h = 64~barrier~one~SYNC ;~if ( h != 64 ) SYNC ;
one barrier left out, before the round h = 128~barrier~one~SYNC ;~if ( h != 128 ) SYNC ;
all barriers left out~barrier~one~SYNC ;~;
L
[ $i = 18 ] || { echo "FAILED: $i spoilt files, expected 18"; exit 1; }
J=$(( $(nproc) > 4 ? 6 : 3 )); { echo "fast.$E right"; echo "small/fast.$E small"; echo "$T/count.$E count -DCOUNTED"; for k in $(seq 18); do echo "$T/b/$k/fast.$E b/$k/t"; done; } > "$T/todo"
while read -r f o x; do while [ $(jobs -rp | wc -l) -ge $J ]; do sleep 0.2; done; (cc "$( [[ $f = /* ]] && echo "$f" || echo "$PWD/$f")" "$T/$o" $x > "$T/$(echo $o | tr / _).log" 2>&1 || { echo "NOT COMPILED $f"; head -5 "$T/$(echo $o | tr / _).log"; }) & done < "$T/todo"
(FMAD=true cc "$PWD/fast.$E" "$T/joined" > /dev/null) & wait
for p in right small count joined $(for k in $(seq 18); do echo b/$k/t; done); do [ -x "$T/$p" ] || { echo "FAILED: $p is missing"; exit 1; }; done; echo "COMPILED $M: the kernel, the small card, the counting one, the one with fused operations allowed, 18 spoilt"
[ "${2:-}" = compile ] && { echo "FAST COMPILE PASSED, nothing was run"; exit 0; }
(python3 -I -c "import sys; sys.path.insert(0, '.'); sys.argv = ['worst.py']; exec(open('worst.py').read())" > "$T/worst" 2> "$T/worst.log") & for k in 1 2 3 4; do python3 -I cases.py 10000 $((700 + k)) > "$T/c$k" & done; wait; [ "$(sha256sum "$T/worst" | cut -c1-64)" = "$(sed -n "s/^INPUTS //p" expected.txt)" ] || { echo "FAILED: expected.txt belongs to other inputs"; exit 1; }; echo "WORST INPUTS $(wc -l < "$T/worst"), the nearest: $(tail -1 "$T/worst.log")"
run() { local want=$1; shift; local o; o=$("$@") || true; echo "$o"; echo "$o" | grep -q "compared $want different 0 .* never written 0 | touched past the end 0 " || { echo "FAILED: expected $want compared, 0 different"; bad=1; }; }
for p in right joined; do echo "-- $p"; run 40 "$T/$p" file "$T/worst"; for k in 1 2 3 4; do run 10000 "$T/$p" file "$T/c$k"; done; done; echo "-- small"; run 10000 "$T/small" file "$T/c1"; echo "-- counting"; run 40 "$T/count" file "$T/worst"; run 10000 "$T/count" file "$T/c2"
for p in right joined small count; do o=$("$T/$p" random 1000 21) || bad=1; echo "$p: $o"; echo "$o" | grep -q "different 0 | matrices 1000 | never written 0 | touched past the end 0 " || bad=1; echo "$o" | awk '/compared/ {if ($3 < 1000000) exit 1}' || { echo "FAILED: fewer than 1,000,000 places"; bad=1; }; done
if [ "${BIG:-1}" = 1 ]; then n=$((49000 * 400)); run $n "$T/right" large 49000 400; fi      # more than two launches of 8,388,607 blocks
echo "-- SPOILT"; caught=0
for k in $(seq 15); do nm=$(cat "$T/b/$k/name"); w=$(cat "$T/b/$k/want"); x=""; [ "$w" = worst ] && { hx=$(grep -oE "FP\(0x[0-9a-f]{16}ull\) \* \(double\)m" "$T/b/$k/fast.$E" | grep -oE "0x[0-9a-f]{16}"); x=$(awk -v h="$hx" '$1 == "EXPECT" && $2 == h {print $4}' expected.txt); [ -n "$x" ] || { echo "FAILED: no expected number for $hx"; exit 1; }; }; o=$("$T/b/$k/t" random 60 5) || true; c=$(echo "$o" | grep -oE "(different|never written|past the end) [0-9]+" | awk '{s += $NF} END {print s+0}' || true)
  first=$(echo "$o" | grep -m1 "^FIRST DIFFERENT" || echo "no other place"); last=$(echo "$o" | tail -1 | cut -d"|" -f1,3,4)
  q=$("$T/b/$k/t" file "$T/worst") || true; d=$(echo "$q" | sed -n 's/.*compared 40 different \([0-9]*\) .*/\1/p'); fw=$(echo "$q" | grep -m1 "^FIRST DIFFERENT" || true); r=$("$T/b/$k/t" file "$T/c3") || true; e=$(echo "$r" | sed -n 's/.*compared 10000 different \([0-9]*\) .*/\1/p')
  echo "SPOILT $k ($nm): ordinary matrices $last | cases $e of 10000 | worst inputs $d of 40 $([ "$w" = worst ] && echo "(expected $x)") | $first | worst: ${fw:-none}"
  if [ "$w" = worst ]; then [ "$d" = "$x" ] || { echo "OTHER THAN EXPECTED"; bad=1; }; [ "$d" = 0 ] && echo "NOT NOTICED spoilt $k ($nm): our inputs do not show an error; that is no assurance that it is right, only the original bound has a proof" || caught=$((caught + 1))
  elif [ $((c + e + d)) -gt 0 ]; then caught=$((caught + 1)); else echo "NOT NOTICED spoilt $k ($nm)"; bad=1; fi; done
z=$(awk '$1 == "EXPECT" && $3 != "1" && $4 == 0' expected.txt | wc -l); echo "SPOILT NOTICED $caught of 15 (expected $((15 - z)): by expected.txt $z smaller bound is not noticed by our inputs)"; [ $caught = $((15 - z)) ] || bad=1
# DEPENDS ON TIMING: a race need not show. Many runs, and what comes out is written down as it is; it never decided about passing, not in the first runs either.
# December 31, 2026: only the words changed, "NOT NOTICED BY TESTING" is now "DEPENDS ON TIMING". Reason: the same kernel was wrong in 28 (T4), 27 (L4), 19 (MI300X) and 0 (A100) of 30 runs.
# 0 of 30 does not say that the kernel is safe on that card, only that 30 runs did not show it. The records of the first runs keep their old words.
for k in 16 17 18; do nm=$(cat "$T/b/$k/name"); hit=0; tot=0; first=""; for s in $(seq ${RUNS:-30}); do o=$("$T/b/$k/t" random 40 $s) || true; c=$(echo "$o" | grep -oE "(different|never written) [0-9]+" | awk '{s += $NF} END {print s+0}' || true); [ "$c" -gt 0 ] && { hit=$((hit + 1)); tot=$((tot + c)); [ -n "$first" ] || first=$(echo "$o" | grep -m1 "^FIRST DIFFERENT" || true); }; done
  echo "BARRIER $k ($nm): wrong in $hit of ${RUNS:-30} runs, $tot places together | ${first:-no other place}"; [ $hit = 0 ] && echo "DEPENDS ON TIMING spoilt $k ($nm): not seen in ${RUNS:-30} runs; that does not make it safe on this card, the theorem does not hold for it" || true; done
[ $bad = 0 ] && echo "FAST ALL PASSED" || { echo "FAST FAILED"; exit 1; }
