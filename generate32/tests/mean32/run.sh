#!/bin/bash
# Tests the printed mean32.c against mean_row of compute-spec/pytorch/sameops.h, and catches spoilt copies.
# usage: run.sh MEAN32_C PYTORCH_DIR ROWS SEED   (on a compute node)
set -u
F=$1; P=$2; H=$(cd $(dirname $0); pwd); T=$(mktemp -d)
echo "files:"; sha256sum $F $P/sameops.h $P/cr/crmath.h
build() { gcc -O2 -std=gnu11 -Wall -Werror -Wno-unused-variable -Danswer=mean32_answer -c $1 -o $T/m.o && g++ -O2 -std=c++17 -I$P -I$P/cr $H/harness.cpp $T/m.o -o $2; }
build $F $T/t || { echo "FAILED: compile"; exit 1; }
fail=0; $T/t $3 $4 || fail=1
python3 $H/spoil.py $F $T/sp > /dev/null
for s in $T/sp/*.c; do
  build $s $T/s 2>/dev/null || { echo "spoilt $(basename $s .c): does not compile"; fail=1; continue; }
  r=$($T/s $3 $4 stop | tail -2 | tr '\n' ' ')
  case "$r" in *FAILED*) echo "spoilt $(basename $s .c): CAUGHT ($r)";; *) echo "spoilt $(basename $s .c): NOT CAUGHT ($r)"; fail=1;; esac
done
rm -rf $T
[ $fail = 0 ] && echo "ALL PASSED" || echo "SOMETHING FAILED"
