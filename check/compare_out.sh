#!/bin/bash
# The output circuit (KC/Out.lean: register -> bf16 number and "not sure") against exact integer arithmetic in Python. Needs `lake build emit` and python3.
# ups: with subnormal results. upx: also with the bit for infinity and NaN (KC/Full.lean).
# Four small configurations on every input, the units of the tables at full size on random inputs (a third of them next to a rounding boundary), and four broken on purpose, which must say FAIL.
cd "$(dirname "$0")/.."; EM=.lake/build/bin/emit
run(){ o=$(python3 check/output.py $EM $1 2>&1 | grep '^OUT'); echo "$o"; case "$1" in *broken) echo "$o" | grep -q '| FAIL$';; *) echo "$o" | grep -q '| PASS$';; esac && echo "  as it should be" || { echo "  NOT as it should be"; echo x >> $BAD; }; }
export -f run; export EM BAD=$(mktemp); N=${N:-200000}
printf '%s\n' "plain 8 4 4 3 4 4 3 0 all" "up 7 4 4 3 4 4 3 0 all" "peak 6 3 3 3 3 4 3 0 all" "flag 5 3 3 3 3 4 3 0 all" "up 7 4 4 3 4 4 3 0 all broken" "flag 5 3 3 3 3 4 3 0 all broken" \
 "plain 24 10 21 8 8 6 5 3970 $N" "flag 36 10 21 8 8 6 5 3971 $N" "flag 38 10 21 8 8 6 5 3971 $N" "peak 36 10 21 8 8 6 5 3971 $N" "up 36 10 21 8 8 6 5 3971 $N" "up 38 10 21 8 8 6 5 3971 $N" "up 38 10 21 8 8 6 5 3971 $N broken" "peak 36 10 21 8 8 6 5 3971 $N broken" \
 "ups 7 4 4 3 4 4 3 62 all" "upx 7 4 4 3 4 4 3 0 all" "upx 6 4 4 3 4 4 3 62 all broken" "ups 38 10 21 8 8 6 5 3971 $N" "upx 38 10 21 8 8 6 5 3971 $N" "upx 38 10 21 8 8 6 5 3971 $N broken" | xargs -P 8 -I{} bash -c 'run "{}"'
[ -s "$BAD" ] && { echo "SOME RESULTS ARE NOT AS THEY SHOULD BE"; exit 1; } || echo "all 20 as they should be"
