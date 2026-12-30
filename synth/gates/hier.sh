#!/bin/bash
# Synthesis with borders kept (hier.py), and three comparisons that together say whether the gates equal the Verilog:
#  A  the unit with borders, flattened again, equals the unit as it was (registers cut, by name)
#  B  every module: its Verilog against its gates (ABC cec), one by one; and the top module: registers, resets, wiring
#  C  gates before placement against gates after placement and timing repair (registers cut, by name)
# usage: hier.sh LISTFILE   lines: NAME KIND n p x w c ew J S CUTS TARGET_NS a|b flat|tree|adders|few|fadd ok|broken
W=$PWD; export W HOME=$W/tmp PATH=$W/eda/bin:$PATH P=$W/pdk/nangate45 EM=$W/bin/emit LIM=${LIM:-300}; export T=$W/tmp/hier_$$; mkdir -p $T $W/design/hier; cd $T
hostname; date; cat $W/VERSION; sha256sum $W/design/hier.py $W/pipe.py; yosys -V | cut -c1-40; echo "limit $LIM s per piece"
cecv(){ # GOLD_SCRIPT GATE_SCRIPT TAG FIELDS: both scripts leave one module; registers cut as NAME.q (in) and NAME.d (out); regs.py accounts for every register bit
 yosys -q -p "$1; rename -top gold; hierarchy -top gold; proc; techmap; splitnets -ports; opt_clean; write_rtlil $3.g.il; aigmap; write_aiger -symbols $3.g.aig" > $3.l1 2>&1 || { echo "ERROR gold $(grep ERROR $3.l1|head -1|cut -c1-120)"; return; }
 yosys -q -p "$2; rename -top gate; hierarchy -top gate; proc; techmap; splitnets -ports; opt_clean; write_rtlil $3.h.il; aigmap; write_aiger -symbols $3.h.aig" > $3.l2 2>&1 || { echo "ERROR gate $(grep ERROR $3.l2|head -1|cut -c1-120)"; return; }
 [ "$(head -1 $3.h.aig | tr -d '\0' | awk '{print $4}')" = 0 ] || { echo "UNDECIDED registers left in the gates"; return; }
 : > $3.f; [ -n "$4" ] && cp $4 $3.f
 rm -f $3.not; local s=$(date +%s) try; for try in $(seq 1 600); do
 R=$(python3 $W/design/regs.py plan $3.g.aig $3.h.aig $3.f $3.mt.v $3.not 2>&1) || { echo "UNDECIDED $(echo "$R" | tail -1 | cut -c1-300)"; return; }
 yosys -q -p "read_rtlil $3.g.il; read_rtlil $3.h.il; read_verilog $3.mt.v; hierarchy -check -top mt; flatten; techmap; opt_clean; aigmap; write_aiger $3.mt.aig" > $3.l3 2>&1 || { echo "ERROR compare $(grep ERROR $3.l3|head -1|cut -c1-200)"; return; }
 grep -qi undriven $3.l1 $3.l2 $3.l3 && { echo "UNDECIDED undriven bits: $(grep -hi undriven $3.l1 $3.l2 $3.l3 | head -1 | cut -c1-120)"; return; }
 n=$(head -1 $3.mt.aig | tr -d '\0' | awk '{print $3" "$5}'); python3 -c "
import sys; i,o=map(int,sys.argv[1].split()); open(sys.argv[2],'wb').write(b'aig %d %d 0 %d 0\n'%(i,i,o)+b'0\n'*o)" "$n" $3.zero.aig
 timeout $LIM yosys-abc -c "cec -n $3.mt.aig $3.zero.aig" > $3.abc 2>&1; rc=$?; e=$(( $(date +%s)-s ))
 # the only failing output says "these two register bits are not always equal": that was our guess, not a claim about the gates. Withdraw it and compare again.
 b=$(grep -q "NOT EQUIVALENT" $3.abc && awk -v k="$(grep -oE '^Output po[0-9]+' $3.abc | head -1 | sed 's/Output po0*//;s/^$/0/')" '$1==k{print $2}' $3.mt.v.tw); [ -n "$b" ] && [ $try -lt 600 ] && { echo "$b" >> $3.not; continue; }; break; done
 if [ $rc = 0 ] && grep -q "are equivalent" $3.abc && [ -s $3.mt.v.base.v ]; then   # the register relations used above must hold at the start too
  yosys -q -p "read_rtlil $3.g.il; read_verilog $3.mt.v.base.v; hierarchy -check -top mt; flatten; techmap; opt_clean; aigmap; write_aiger $3.b.aig" > $3.l4 2>&1 || { echo "ERROR start $(grep ERROR $3.l4|head -1|cut -c1-200)"; return; }
  grep -qi undriven $3.l4 && { echo "UNDECIDED undriven bits in the start check"; return; }
  n=$(head -1 $3.b.aig | tr -d '\0' | awk '{print $3" "$5}'); python3 -c "
import sys; i,o=map(int,sys.argv[1].split()); open(sys.argv[2],'wb').write(b'aig %d %d 0 %d 0\n'%(i,i,o)+b'0\n'*o)" "$n" $3.zero0.aig
  timeout $LIM yosys-abc -c "cec -n $3.b.aig $3.zero0.aig" > $3.abc0 2>&1; grep -q "are equivalent" $3.abc0 || { echo "UNDECIDED start of the register relations not confirmed: $(tail -1 $3.abc0 | cut -c1-100) | $R"; return; }
  R="$R; the ${n#* } relations between register bits also hold at the start (any contents, 4 clocks of reset)"; e=$(( $(date +%s)-s )); fi
 if [ $rc = 124 ]; then echo "TIMEOUT $e s"; elif [ -n "$b" ]; then echo "UNDECIDED $e s: too many wrong guesses about equal register bits | $R"; elif grep -q "NOT EQUIVALENT" $3.abc; then echo "DIFFERENT $e s | $R"; elif grep -q "are equivalent" $3.abc; then echo "NO_DIFFERING_INPUT $e s | $R"; else echo "UNDECIDED $(tail -1 $3.abc|cut -c1-120)"; fi; }
export -f cecv
one(){ set -- $1; N=$1; K=$2; S=${10}; C=${11}; PER=${12}; RE=${13}; H=${14}; OK=${15}; D=${N}_S${S}_c${C}_p$PER${RE}_$H; [ $OK != ok ] && D=${D}_$OK; LIB=$P/lib/NangateOpenCellLibrary_typical.lib; EK=${K/plain/flag}; START=; case $K in up+sub|upx+sub|upc+sub) START=126;; esac; CO=; [ $RE = b ] && { printf 'set_driving_cell BUF_X1\nset_load 10.0 [all_outputs]\n' > $D.constr; CO="-constr $D.constr"; }
 $EM comb $EK comb $3 $4 $5 $6 $7 $8 $9 > $D.c.v; START=$START python3 $W/pipe.py $D.c.v $K $S $C unit > $D.u.v || { echo "HIER $D ERROR pipe"; return; }
 if [ $H = flat ]; then cp $D.u.v $D.v; FL=-flatten; else python3 $W/design/hier.py $D.u.v $H > $D.v 2> $D.mods || { echo "HIER $D ERROR hier $(tail -1 $D.mods)"; return; }; FL=; fi
 RG=$(grep -oE "reg \[[0-9]+:0\] \w+" $D.u.v | awk '{print $3}' | sort -u); python3 -c "import re,sys
for w,n in sorted(set(re.findall(r'reg \[(\d+):0\] (\w+)',open(sys.argv[1]).read()))): print(n,int(w)+1)" $D.u.v > $D.regs; KEEP="rename -hide w:*"; for r in $RG; do KEEP="$KEEP w:$r %d w:$r?[0123456789]* %d"; done;
 PS=$(python3 -c "print(int(float('$PER')*1000))"); t0=$(date +%s)
 timeout 20m yosys -q -p "read_verilog $D.v; synth $FL -top top; dfflibmap -liberty $LIB; abc -liberty $LIB -D $PS $CO; setundef -zero; hilomap -hicell LOGIC1_X1 Z -locell LOGIC0_X1 Z; cd top; $KEEP; cd ..; splitnets; opt_clean -purge; write_verilog -noattr -noexpr -nohex -nodec $D.net.v" > $D.ylog 2>&1 || { echo "HIER $D ERROR synth $(grep ERROR $D.ylog)"; return; }
 cat > $D.tcl <<TCL
read_lef $P/lef/NangateOpenCellLibrary.tech.lef
read_lef $P/lef/NangateOpenCellLibrary.macro.mod.lef
read_liberty $LIB
read_verilog $D.net.v
link_design top
create_clock -name clk -period $PER [get_ports clk]
initialize_floorplan -utilization 40 -aspect_ratio 1 -core_space 2 -site FreePDK45_38x28_10R_NP_162NW_34O
source $P/make_tracks.tcl
place_pins -hor_layers metal3 -ver_layers metal2
source $P/setRC.tcl
set_wire_rc -signal -layer metal3
set_wire_rc -clock -layer metal6
global_placement -density 0.6
estimate_parasitics -placement
repair_design
repair_timing -setup
detailed_placement
estimate_parasitics -placement
puts "REPAIRED [sta::worst_slack_cmd max]"
write_verilog $D.fin.v
report_design_area
exit
TCL
 timeout 40m openroad -no_init -exit $D.tcl > $D.olog 2>&1; rc=$?
 echo "HIER $D | $(awk -v p=$PER '/^REPAIRED/{s=$2*1e9} /esign area/{a=$3} END{printf "slack %.4f delay %.3f area %s at %.2f",s,p-s,a,(p-s)*a/1000}' $D.olog) | $(( $(date +%s)-t0 )) s exit $rc $(grep -hE 'ERROR' $D.ylog $D.olog | head -1 | cut -c1-160)"
 cp $D.v $D.net.v $D.fin.v $W/design/hier/ 2>/dev/null; [ $H = flat ] && [ $OK != also ] && return
 # registers nobody reads must stay in the comparison: marked before anything is cleaned away
 HOLD="setattr -set keep 1"; for r in $RG; do HOLD="$HOLD w:$r %u w:$r?[0123456789]* %u"; done; HOLD=$(echo "$HOLD" | sed -E 's/^(setattr -set keep 1 w:[^ ]+) %u/\1/')
 L="read_liberty -ignore_miss_func $LIB"; CUT="proc; flatten; $HOLD; opt_clean; simplemap t:\$dff; splitnets -ports; $KEEP; expose -dff -evert-dff; opt_clean"
 case $OK in broken|breg*) cp $D.net.v $D.nb.v; python3 - $D.nb.v $OK <<'PY'
import re,sys,random
t=open(sys.argv[1]).read(); random.seed(1)
if sys.argv[2]=="broken":
    m=random.choice([x for x in re.finditer(r"  (NAND2|AND2|OR2|NOR2)_X(\d) ",t)]); n={"NAND2":"NOR2","NOR2":"NAND2","AND2":"OR2","OR2":"AND2"}[m[1]]; new=f"  {n}_X{m[2]} "; say=f"{m[1]} -> {n}"
else:   # one register bit: breg0 its input tied to 0, bregx it stores its neighbour's value
    F=list(re.finditer(r"  DFF_X\d \S+ *\(.*?\);",t,re.S)); m=random.choice(F); d=re.search(r"\.D\((.*?)\)",m[0]); o=re.search(r"\.D\((.*?)\)",random.choice([f for f in F if f[0]!=m[0]])[0])[1]
    new=m[0].replace(d[0],".D(1'b0)" if sys.argv[2]=="breg0" else f".D({o})"); say="register "+re.search(r"\.Q\((.*?)\)",m[0])[1]+f" input {d[1]} -> "+("0" if sys.argv[2]=="breg0" else o)
mod=re.findall(r"\nmodule (\w+)",t[:m.start()])[-1]; open(sys.argv[1],"w").write(t[:m.start()]+new+t[m.end():]); print("BROKE",say,"in",mod)
PY
 cp $D.nb.v $D.net.v;; esac
 [ $H != flat ] && { export LIM0=$LIM; ( export LIM=${LIMA:-900}; echo "HIER_A $D | borders added, nothing changed: $(cecv "read_verilog $D.u.v; hierarchy -top top; $CUT" "read_verilog $D.v; hierarchy -top top; $CUT" $D.A $D.regs)" ) & }
 if [ $H != flat ]; then
 MS=$(grep -oE "^module \w+" $D.v | awk '$2!="top"{print $2}'); BB=$(for m in $MS; do echo -n "blackbox $m; "; done)
 for m in $MS; do echo "$D|$m"; done | xargs -P 4 -I{} bash -c 'x="{}"; D=${x%|*}; m=${x#*|}; echo "HIER_B $D $m | $(cecv "read_verilog $D.v; hierarchy -top $m; proc; opt_clean" "'"$L"'; read_verilog $D.net.v; hierarchy -top $m; proc; flatten; opt_clean" $D.B$m)"'
 X="flatten; opt_clean; simplemap t:\$dff; splitnets -ports; $KEEP; expose -dff -evert-dff -evert; opt_clean"
 echo "HIER_B $D top | $(cecv "read_verilog $D.v; hierarchy -top top; proc; $BB $X" "$L; read_verilog $D.net.v; hierarchy -top top; proc; $BB $X" $D.Btop $D.regs)"; fi
 echo "HIER_C $D | before against after placement: $(cecv "$L; read_verilog $D.net.v; hierarchy -top top; $CUT" "$L; read_verilog $D.fin.v; hierarchy -top top; $CUT" $D.C $D.regs)"; wait; }
export -f one; cat $W/$1 | xargs -P 4 -I{} bash -c 'one "{}"'; echo HIER_DONE; date
