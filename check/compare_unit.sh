#!/bin/bash
# One whole step: the Lean circuit against its printed Verilog (Icarus Verilog), all inputs and all register contents.
# usage: check/compare_unit.sh KIND n p x w c ew J [ref|broken|refbroken]     KIND = flag, fixed, peak, up, or up+sub, upx+sub (stored operands, KC/Subnormal.lean, KC/Full.lean). Run `lake build emit` first.
# ref: the second printer, which writes every width out. broken: one bit is wrong on purpose, the comparison must report it.
set -e
# with 1 significand bit the bit that is cleared is always 0, so nothing would be broken and the comparison would rightly pass: not a test
[[ "$9" == *broken && "$3" -lt 2 ]] && { echo "broken needs p >= 2: with p = 1 the change has no effect"; exit 2; }
EM=$(cd "$(dirname "$0")/.." && pwd)/.lake/build/bin/emit; export EM
export K=$1 N=$2 PB=$3 P=$3; case $1 in *+*) PB=$(($3-1));; esac   # stored operands: no hidden bit
export X=$4 WW=$5 C=$6 EW=$7 J=$8 T=$(mktemp -d); mkdir -p $T
case "$9" in ref*) PR=ref;; *) PR=comb;; esac; echo "printer: $PR"; $EM $PR $K unit $N $P $X $WW $C $EW $J > $T/u.v
if [[ "$9" == *broken ]]; then awk '!d && /^  wire \[[0-9]+:0\] t[0-9]+ = /{n++; if(n=='$((2*N+3))'){sub(/= /,"= (");sub(/;$/,") \\& ~1;");d=1;print "// BROKEN ON PURPOSE"}}{print}' $T/u.v > $T/b.v; mv $T/b.v $T/u.v; grep -A1 BROKEN $T/u.v; fi
R=$($EM fields $K $WW $EW | awk '{s+=$2} END{print s}'); B=$((2*N*(1+PB+X)+R)); TOT=$((1<<B)); export S=$((TOT/64)); echo "$K n=$N p=$P x=$X w=$WW c=$C ew=$EW J=$J: input bits $((B-R)), register bits $R, cases $TOT"
python3 - $K $N $PB $X $WW $C $EW > $T/tb.v <<'PY'
import sys,os,subprocess
F=subprocess.run([os.environ["EM"],"fields",sys.argv[1],sys.argv[5],sys.argv[7]],capture_output=True,text=True,check=True).stdout.split("\n")[:-1]
k=sys.argv[1];n,p,x,w,c,ew=map(int,sys.argv[2:]);L=1+p+x;B=2*n*L;con=[]
for j in range(2*n):
    z='ab'[j%2];i=j//2;o=j*L;con+=[f".{z}e{i}(k[{o+x-1}:{o}])",f".{z}m{i}(k[{o+x+p-1}:{o+x}])",f".{z}s{i}(k[{o+x+p}])"]
if k=='fixed': R=w;con+=[f".rr(k[{B+w-1}:{B}])"]
else:
    R=0   # last field lowest, widths from Lean (emit fields)
    for l in reversed(F): s,b=l.split(); con.append(f".{s}(k[{B+R+int(b)-1}:{B+R}])"); R+=int(b)
print(f"module tb;reg [{B+R}:0] k,hi;wire [{R-1}:0] r;unit u({','.join(con)},.out(r));")
print('initial begin if(!$value$plusargs("lo=%d",k))$finish;if(!$value$plusargs("hi=%d",hi))$finish;for(k=k;k<hi;k=k+1)begin #1 $display("%0d",r);end $finish;end endmodule')
PY
iverilog -g2012 -o $T/sim $T/tb.v $T/u.v
one(){ a=$(($1*S)); b=$((a+S)); $EM utable $K $N $P $X $WW $C $EW $J $a $b > $T/l$1; vvp -n $T/sim +lo=$a +hi=$b | grep -v finish > $T/v$1
 paste -d' ' $T/l$1 $T/v$1 | awk 'NF==2{c++; if($1!=$2)m++; if($1%2)f++} END{print "PART",c+0,m+0,f+0}'; rm $T/l$1 $T/v$1; }
export -f one; seq 0 63 | xargs -P 8 -I{} bash -c 'one {}' > $T/res
awk -v want=$TOT '/^PART/{k++;c+=$2;m+=$3;f+=$4} END{printf "compared %d / expected %d / mismatches %d ; parts %d of 64 ; last output bit set %d\n",c,want,m,k,f; print "RESULT",(c==want&&k==64&&m==0)?"PASS":"FAIL"}' $T/res; rm -r $T
