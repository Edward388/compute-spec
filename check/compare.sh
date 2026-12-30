#!/bin/bash
# The Lean circuit (KC/Circuit.lean, read on numbers) against the Verilog printed from it, on ALL inputs.
# Usage: check/compare.sh n p x w c [broken]     needs: lake build emit, Icarus Verilog, python3
#   n products, p significand bits, x exponent bits, window w, c carry bits (n <= 2^c). Input bits: 2n(1+p+x), keep below 26.
#   "broken" clears one bit of one aligned term in the Verilog on purpose; the result must then be FAIL.
set -e
[ $# -ge 5 ] || { echo "usage: $0 n p x w c [broken]"; exit 1; }
export N=$1 P=$2 X=$3 WW=$4 C=$5 T=$(mktemp -d); cd "$(dirname "$0")/.."; export EM=$PWD/.lake/build/bin/emit
$EM verilog block $N $P $X $WW $C > $T/block.v
if [ "$6" = broken ]; then awk '!d && / >> /{sub(/= /,"= (");sub(/;$/,") \\& ~1;");d=1;print "// BROKEN ON PURPOSE"}{print}' $T/block.v > $T/b.v; mv $T/b.v $T/block.v; grep -A1 BROKEN $T/block.v; fi
TOT=$((1<<(2*N*(1+P+X)))); export S=$((TOT/64)); echo "n=$N p=$P x=$X w=$WW c=$C: inputs $TOT"
python3 - $N $P $X $WW $C > $T/tb.v <<'PY'
import sys
n,p,x,w,c=map(int,sys.argv[1:]);L=1+p+x;B=2*n*L;con=[]
for j in range(2*n):
    z='ab'[j%2];i=j//2;o=j*L;con+=[f".{z}e{i}(k[{o+x-1}:{o}])",f".{z}m{i}(k[{o+x+p-1}:{o+x}])",f".{z}s{i}(k[{o+x+p}])"]
print(f"module tb;reg [{B}:0] k,hi;wire neg,lp,ln;wire [{w+c-1}:0] mag;wire [{x}:0] ex;block u({','.join(con)},.neg(neg),.mag(mag),.exp(ex),.lost_pos(lp),.lost_neg(ln));wire [{w+c+x+3}:0] r={{neg,mag,ex,lp,ln}};")
print('initial begin if(!$value$plusargs("lo=%d",k))$finish;if(!$value$plusargs("hi=%d",hi))$finish;for(k=k;k<hi;k=k+1)begin #1 $display("%0d",r);end $finish;end endmodule')
PY
iverilog -g2012 -o $T/sim $T/tb.v $T/block.v
one(){ a=$(($1*S)); b=$((a+S)); $EM table $N $P $X $WW $C $a $b > $T/l$1; vvp -n $T/sim +lo=$a +hi=$b | grep -v finish > $T/v$1
 paste -d' ' $T/l$1 $T/v$1 | awk 'NF==2{c++; if($1!=$2)m++; if($1%4>0)f++} END{print "PART",c+0,m+0,f+0}'; rm $T/l$1 $T/v$1; }
export -f one; seq 0 63 | xargs -P ${JOBS:-8} -I{} bash -c 'one {}' > $T/res
awk -v want=$TOT '/^PART/{k++;c+=$2;m+=$3;f+=$4} END{printf "inputs compared %d / expected %d / mismatches %d ; with a flag raised %d\n",c,want,m,f; print "RESULT",(c==want&&k==64&&m==0)?"PASS":"FAIL"}' $T/res
