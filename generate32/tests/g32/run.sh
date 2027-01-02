#!/bin/bash
# Tests the printed fp32 files in generate_g against gen.py, and catches spoilt copies. usage: run.sh NCASES SEED (run from the lean folder, on a compute node)
set -u
D=$(pwd)/generate_g; T=$(mktemp -d); H=$(pwd)/tests/g32
echo "files:"; sha256sum $D/answer32_f32.c $D/answer32_b16.c
python3 $H/gen.py $1 $2 $T/cases.bin || exit 1
fail=0
for k in f32 b16; do
  f=$D/answer32_$k.c; flag=""; [ $k = b16 ] && flag=-DB16
  gcc -O2 -std=gnu11 -Wall -Werror -Wno-unused-variable -Wno-unused-function $flag -DANSWER="\"$f\"" $H/harness.c -o $T/t_$k || { echo "FAILED: compile $k"; fail=1; continue; }
  echo "== $k  (compiled: $(sha256sum $f | cut -c1-16))"; $T/t_$k $T/cases.bin || fail=1
  python3 $H/spoil.py $f $T/sp_$k $k >/dev/null
  for s in $T/sp_$k/*.c; do
    gcc -O2 -std=gnu11 $flag -DANSWER="\"$s\"" $H/harness.c -o $T/s 2>/dev/null || { echo "spoilt $(basename $s): does not compile"; continue; }
    r=$($T/s $T/cases.bin | tail -2 | tr '\n' ' ')
    case "$r" in *FAILED*) echo "spoilt $k $(basename $s .c): CAUGHT ($r)";; *) echo "spoilt $k $(basename $s .c): NOT CAUGHT ($r)"; fail=1;; esac
  done
done
rm -rf $T
[ $fail = 0 ] && echo "ALL PASSED" || echo "SOMETHING FAILED"
