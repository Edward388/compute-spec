#!/bin/bash
# Circuits with fixed adder rows, from the reference text printed from Lean to the very file that was synthesized, in small steps, every step for all inputs (ABC):
#   ref = K0 (printed text) = K1 = ... = Kall (csa.py, one more row each time) = the synthesized file with its pipeline registers as wires.
# The 8 x 8 bit products are common inputs of both sides and their operands are compared as outputs (mulcut.py): equal operands give equal products.
# usage: fix_cec.sh LISTFILE    lines: NAME KIND n p x w c ew J S CUTS
W=$PWD; export W LIM=${LIM:-900} PATH=$W/eda/bin:$PATH EM=$W/bin/emit T=$W/tmp/fixc_$$; mkdir -p $T; cd $T; hostname; date; sha256sum $W/synth/csa.py $EM; echo "limit $LIM s"
cp $W/synth/rows/mulcut.py $W/synth/rows/order.py .
prep(){ set -- $1; N=$1; K=$2; S=${10}; C=${11}; D=${N}_S${S}_c$C; mkdir -p $D; F=$(ls $W/tmp/syn4_*/${D}_p*.v | grep -vE '\.(c|net|fin|f)\.v$' | head -1); [ -n "$F" ] || { echo "FIXC $D no file"; return; }
 same=$(ls $W/tmp/syn4_*/${D}_p*.v | grep -vE '\.(c|net|fin|f)\.v$' | xargs sha256sum | cut -c1-16 | sort -u | wc -l); $EM fields ${K%+*} $6 $8 > $D/f; $EM comb $K comb $3 $4 $5 $6 $7 $8 $9 > $D/v.v; $EM ref $K gold $3 $4 $5 $6 $7 $8 $9 > $D/ref.0
 for k in 0 1 2 3 4 5 6 7; do python3 $W/synth/csa.py $D/v.v $k > $D/K$k.0; done; python3 $W/synth/csa.py $D/v.v all | cmp -s - $D/K7.0 || { echo "FIXC $D more than 7 rows"; return; }
 cmp -s <(sed '$d' $D/K0.0) $D/v.v || cmp -s $D/K0.0 $D/v.v || { echo "FIXC $D K0 is not the printed text"; return; }
 python3 $W/synth/rows/unclock.py $F $D/f > $D/file.0 || { echo "FIXC $D unclock"; return; }; awk '!d && / \^ /{sub(/= /,"= (");sub(/;$/,") \\& ~1;");d=1}{print}' $D/K3.0 > $D/B3.0; awk '!d && / \^ /{sub(/= /,"= (");sub(/;$/,") \\& ~1;");d=1}{print}' $D/file.0 > $D/Bfile.0; cmp -s $D/B3.0 $D/K3.0 && echo "FIXC $D nothing broken"
 # one input wire of one multiplier replaced by that of its neighbour; every multiplier of both ends on all 65,536 inputs, counted, and one spoiled multiplier
 python3 -c "import re,sys
t=open(sys.argv[1]).read(); m=list(re.finditer(r' = (\w+) \* (\w+);',t)); assert len(m)>1; a,b=m[1],m[0]; print(t[:a.start(1)]+b[1]+t[a.end(1):],end='')" $D/file.0 > $D/Bwire.0 || echo "FIXC $D nothing rewired"; cmp -s $D/Bwire.0 $D/file.0 && echo "FIXC $D nothing rewired"
 for x in ref file; do echo "FIXC $D $(python3 $W/check/mul_full.py $D/$x.0 $4 $3 2>&1 | tail -1)"; done; echo "FIXC $D broken $(python3 $W/check/mul_full.py $D/file.0 $4 $3 broken 2>&1 | tail -1)"
 for x in ref K0 K1 K2 K3 K4 K5 K6 K7 file B3 Bfile Bwire; do python3 order.py $D/$x.0 > $D/$x.v; python3 mulcut.py $D/$x.v $4 > $D/$x.n || { echo "FIXC $D mulcut $x"; return; }; python3 order.py $D/$x.v > $D/$x.t && mv $D/$x.t $D/$x.v; t=$(grep -oE "^module \w+" $D/$x.v | awk '{print $2}')
  yosys -q -p "read_verilog $D/$x.v; hierarchy -check -top $t; proc; flatten; opt_clean; techmap; opt_clean; aigmap; write_aiger $D/$x.aig" > $D/$x.y 2>&1 || echo "FIXC $D ERROR yosys $x"; done
 PB=$4; case $K in *+*) PB=$(($4-1));; esac; RB=$(awk '{s+=$2} END{print s}' $D/f); echo "$((2*$3*(1+PB+$5)+RB+2*$3*$4)) 0 $((RB+2*$3*$4))" > $D/want; echo "FIXC $D synthesized file $(sha256sum $F | cut -c1-16), all targets the same file: $([ $same -le 1 ] && echo yes || echo no), register bits $RB"; }
one(){ D=$1; A=$2; B=$3; w=$(cat $D/want 2>/dev/null) || return; for x in $A $B; do [ "$(head -1 $D/$x.aig | tr -d '\0' | awk '{print $3,$4,$5}')" = "$w" ] || { echo "FIXC $D $A=$B INCOMPLETE"; return; }; [ "$(grep -E '^  (in|out)put' $D/$x.v)" = "$(grep -E '^  (in|out)put' $D/ref.v)" ] || { echo "FIXC $D $A=$B ERROR ports"; return; }; done
 s=$(date +%s); timeout $LIM yosys-abc -c "cec $D/$A.aig $D/$B.aig" > $D/$A-$B.abc 2>&1; rc=$?; if [ $rc = 124 ]; then R=TIMEOUT; elif grep -q "NOT EQUIVALENT" $D/$A-$B.abc; then R=DIFFERENT; elif grep -q "are equivalent" $D/$A-$B.abc; then R=NO_DIFFERING_INPUT; else R=UNDECIDED; fi
 echo "FIXC $D $A=$B | $w on both sides | $R | $(( $(date +%s)-s )) s"; }
export -f prep one; cat $W/$1 | xargs -P 16 -I{} bash -c 'prep "{}"'
while read -r a b c d e f g h i S C; do for p in "ref K0" "K0 K1" "K1 K2" "K2 K3" "K3 K4" "K4 K5" "K5 K6" "K6 K7" "K7 file" "B3 K3" "K7 Bfile" "K7 Bwire"; do echo "${a}_S${S}_c$C $p"; done; done < $W/$1 | xargs -P 16 -L 1 bash -c 'one $0 $1 $2'; echo FIXC_DONE; date
