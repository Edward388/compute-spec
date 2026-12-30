#!/bin/bash
# The output circuit as it is synthesized, selector included, against the reference text printed from Lean, for all inputs (ABC). Then: no undefined value in any of these files.
# usage: sel_cec.sh LISTFILE    lines as in synth_out.sh, last field a|b, then optionally broken
W=$PWD; export W PATH=$W/eda/bin:$PATH EM=$W/bin/emit T=$W/tmp/sel_$$ LIM=${LIM:-600}; mkdir -p $T; cd $T; hostname; date; sha256sum $EM $W/synth/pipe.py; yosys -V | cut -c1-40
one(){ set -- $1; N=$1; K=$2; NS=$7; S=${10}; C=${11}; B=${14:-ok}; D=${N}_S${S}_c${C}_n${NS}_$B; $EM out $K comb $3 10 21 8 8 $4 $5 $6 > $D.c.v; $EM outref $K refo $3 10 21 8 8 $4 $5 $6 > $D.r.v
 python3 $W/synth/pipe.py $D.c.v $K $S $C feed $NS > $D.v || { echo "SELC $D ERROR pipe"; return; }; [ $B = ok ] && python3 $W/synth/no_x.py $D.v; BB=; [ $B = broken ] && BB=broken
 E=$(python3 $W/synth/rows/sel_ref.py $D.v $D.r.v $NS $D.g.v $D.o.v $BB 2>&1 | tail -1); case "$E" in [0-9]*\ [0-9]*) ;; *) echo "SELC $D ERROR $E"; return;; esac
 for q in "g gate" "o gold"; do set -- $q; yosys -q -p "read_verilog $D.$1.v; hierarchy -check -top $2; proc; flatten; opt_clean; techmap; aigmap; write_aiger $D.$1.aig" > $D.y$1 2>&1 || { echo "SELC $D ERROR yosys $(tail -1 $D.y$1)"; return; }; done; s=$(date +%s)
 a=$(head -1 $D.g.aig | tr -d '\0' | awk '{print $3,$4,$5}'); b=$(head -1 $D.o.aig | tr -d '\0' | awk '{print $3,$4,$5}'); w=$(echo $E | awk '{print $1,0,$2}'); [ "$a" = "$w" ] && [ "$b" = "$w" ] || { echo "SELC $D INCOMPLETE bits $a and $b, expected $w"; return; }
 cmp -s <(grep -E "^  (in|out)put" $D.g.v) <(sed -n '/^module gold/,$p' $D.o.v | grep -E "^  (in|out)put") || { echo "SELC $D ERROR ports"; return; }
 timeout $LIM yosys-abc -c "cec $D.g.aig $D.o.aig" > $D.abc 2>&1; rc=$?; if [ $rc = 124 ]; then R=TIMEOUT; elif grep -q "NOT EQUIVALENT" $D.abc; then R=DIFFERENT; elif grep -q "are equivalent" $D.abc; then R=NO_DIFFERING_INPUT; else R=UNDECIDED; fi
 echo "SELC $D | bits in, registers left, bits out: $w on both sides | $R | $(( $(date +%s)-s )) s"; }
export -f one; cat $W/$1 | xargs -P 16 -I{} bash -c 'one "{}"'; echo SELC_DONE; date
