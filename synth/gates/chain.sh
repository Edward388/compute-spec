#!/bin/bash
# The circuit of the table (synthesized without borders), Verilog to gates in small steps: every intermediate result of the synthesis is saved and compared with the next one (ABC, registers cut by name, every bit accounted for).
# The steps are the commands of 'synth -flatten' and of synth3.sh, one by one; the final netlist must be the same text as the one that was placed for the table, otherwise nothing counts.
# Output circuits (synth_out.sh) work the same way: FROM='.../tmp/outs_*', names end in _nSHARE.
# usage: chain.sh NAME...   NAME_S_c_pTARGETr as in the tables, from tmp/syn3_*; a trailing =broken puts one wrong gate after mapping
W=$PWD; export W HOME=$W/tmp PATH=$W/eda/bin:$PATH P=$W/pdk/nangate45 LIM=${LIM:-900} GOLDSELF=1 T=$W/tmp/chain_$$; mkdir -p $T; cd $T; hostname; date; sha256sum $W/design/regs.py; yosys -V | cut -c1-40; echo "limit $LIM s per step"
eval "$(sed -n '/^cecv()/,/^export -f cecv/p' $W/design/hier.sh)"
STEPS_=("begin|" "flattened|hierarchy -check -top top; proc; flatten; opt_expr; opt_clean; check" "optimized 1|opt -nodffe -nosdff; fsm; opt" "narrowed|wreduce; peepopt; opt_clean" "sums merged|alumacc" "shared|share" "optimized 2|opt; memory -nomap; opt_clean; opt -fast -full; memory_map; opt -full" "simple gates|techmap; opt -fast" "simple gates optimized|abc -fast; opt -fast; hierarchy -check; check" "flip-flops of the library|dfflibmap -liberty LIB" "gates of the library|abc -liberty LIB -D PS CO" "netlist|setundef -zero; hilomap -hicell LOGIC1_X1 Z -locell LOGIC0_X1 Z; splitnets; opt_clean -purge")
# FIX=1: the circuits with fixed adder rows (NAME_fix): no alumacc, no share, as in their synthesis
[ -n "$FIX" ] && for i in ${!STEPS_[@]}; do case "${STEPS_[$i]}" in "sums merged|"*) STEPS_[$i]="sums merged (off)|opt_clean";; "shared|"*) STEPS_[$i]="shared (off)|opt_clean";; esac; done
make_(){ X=$1; D=${X%=broken}; LIB=$P/lib/NangateOpenCellLibrary_typical.lib; s=$(ls ${FROM:-$W/tmp/syn3_*}/$D.fin.v 2>/dev/null | tail -1); s=${s%/*}; [ -n "$s" ] || { echo "CHAIN $X | not found"; return; }
 mkdir -p "$T/$X"; cd "$T/$X"; cp "$s/$D.v" u.v; cp "$s/$D.net.v" net.v; cp "$s/$D.fin.v" fin.v; E_=${D%_n[0-9]*}; RE=${E_: -1}; PER=$(echo $E_ | sed -E 's/.*_p([0-9.]+)[ab]$/\1/'); PS=$(python3 -c "print(int(float('$PER')*1000))"); CO=; [ $RE = b ] && { printf 'set_driving_cell BUF_X1\nset_load 10.0 [all_outputs]\n' > c.constr; CO="-constr c.constr"; }
 python3 -c "import re,sys
for w,n in sorted(set(re.findall(r'reg \[(\d+):0\] (\w+)',open('u.v').read()))): print(n,int(w)+1)" > regs
 # write_rtlil sorts the design and so changes what later commands produce: every intermediate result comes from its own run from the start, and one run without saving must give the netlist of the table
 Y="read_verilog u.v"; : > jobs; for i in $(seq 0 $((${#STEPS_[@]}-1))); do c=${STEPS_[$i]#*|}; c=${c//LIB/$LIB}; c=${c//PS/$PS}; c=${c//CO/$CO}; [ $i = 0 ] && c="hierarchy -top top"; [ $i != 0 ] && Y="$Y; $c" || Y0="$Y; $c"; [ $i = 0 ] && echo "$Y0; write_rtlil s0.il" >> jobs || echo "$Y; write_rtlil s$i.il" >> jobs; done
 echo "$Y; write_verilog -noattr -noexpr -nohex -nodec mine.v" >> jobs; tr '\n' '\0' < jobs | xargs -0 -P 13 -I{} sh -c 'yosys -q -p "$1" >> y.log 2>&1 || echo "ERROR run" >> y.log' _ {}; grep -q ERROR y.log && { echo "CHAIN $X | ERROR synth $(grep ERROR y.log | head -1)"; return; }
 cmp -s <(sed 1d mine.v) <(sed 1d net.v) && echo "CHAIN $X | same netlist text as in the table: yes $(sha256sum net.v | cut -c1-12), registers in the source $(awk '{s+=$2} END{print s}' regs) bits" || { echo "CHAIN $X | same netlist text as in the table: NO, stopped"; rm -f s*.il; return; }
 python3 $W/design/widen.py regs s2.il $(for i in $(seq 3 10); do echo s$i.il; done) > widen.txt 2>&1 || { echo "CHAIN $X | ERROR widen $(tail -1 widen.txt)"; rm -f s*.il; return; }; echo "CHAIN $X | $(tail -1 widen.txt)"
 for f in net fin; do python3 $W/design/alias.py s10.il regs $f.v > ${f}2.v 2> $f.al || { echo "CHAIN $X | ERROR names $(tail -1 $f.al)"; rm -f s*.il; return; }; done; echo "CHAIN $X | $(tail -1 net.al)"
 rt=$(ls -t $W/tmp/route_*/$D/$D.rt.v 2>/dev/null | head -1); [ -n "$rt" ] && { sed -E '/^ *(FILLCELL|TAPCELL)_X[0-9]+ .*;$/d' $rt > rt.v; python3 $W/design/alias.py s10.il regs rt.v > rt2.v 2> rt.al; cp ${rt%.rt.v}.fin.v rfin.v; cmp -s rfin.v fin.v && : > rt.same; }
 if [ $X != $D ]; then python3 - <<'PY'
import re,random
t=open("fin2.v").read(); random.seed(3); m=random.choice([x for x in re.finditer(r"\b(NAND2|NOR2)_X(\d) ",t)]); n={"NAND2":"NOR2","NOR2":"NAND2"}[m[1]]
open("fin2.v","w").write(t[:m.start()]+f"{n}_X{m[2]} "+t[m.end():]); print("BROKE",m[0],"->",n,"in the gates after placement")
PY
 fi; }
step_(){ X=${1%|*}; i=${1#*|}; cd "$T/$X" 2>/dev/null || return; [ -f s0.il ] || return; LIB=$P/lib/NangateOpenCellLibrary_typical.lib; RG=$(awk '{print $1}' regs); KEEP="rename -hide w:*"; HOLD=; for q in $RG; do KEEP="$KEEP w:$q %d w:$q?[0123456789]* %d"; HOLD="$HOLD setattr -set keep 1 w:$q w:$q?[0123456789]* %u;"; done
 CUT="hierarchy -top top; proc; flatten; $HOLD opt_clean; simplemap t:\$dff t:\$sdff t:\$dffe t:\$sdffe t:\$sdffce t:\$adff; dfflegalize -cell \$_DFF_P_ x; splitnets -ports; $KEEP; expose -dff -evert-dff; opt_clean"; L="read_liberty -ignore_miss_func $LIB"; n=${#STEPS_[@]}
 a="read_rtlil s$i.il"; b="read_rtlil s$((i+1)).il"; na=; [ $i -lt $n ] && na=${STEPS_[$i]%%|*}; [ $i = 0 ] && na=Verilog
 if [ $i = $((n-1)) ]; then b="read_verilog fin2.v"; nb="after placement"; a="read_verilog net2.v"; elif [ $i = $n ]; then [ -f rt2.v ] || { echo "STEP $X $i | after placement -> after routing | not routed"; return; }; [ -f rt.same ] || { echo "STEP $X $i | routed from another file"; return; }; na="after placement"; a="read_verilog fin2.v"; b="read_verilog rt2.v"; nb="after clock tree and routing"; elif [ $i = $((n-2)) ]; then b="read_verilog net2.v"; nb="netlist"; else nb=${STEPS_[$((i+1))]%%|*}; fi
 echo "STEP $X $i | $na -> $nb | $(cecv "$L; $a; $CUT" "$L; $b; $CUT" S$i regs)"; }
export -f make_ step_; export STEPSTR="$(declare -p STEPS_)"; printf '%s\n' "$@" | xargs -P 2 -I{} bash -c 'eval "$STEPSTR"; make_ "{}"'
for x in "$@"; do for i in ${ONLY:-3 5 9 4 7 6 8 2 1 0 10 11 12}; do echo "$x|$i"; done; done | xargs -P 16 -I{} bash -c 'eval "$STEPSTR"; step_ "{}"'; echo CHAIN_DONE; date
