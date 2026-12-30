#!/bin/bash
# Area and speed of whole units with 1, 2 or 3 pipeline stages: Lean -> Verilog -> pipe.py -> Yosys -> OpenROAD. Nangate45 open cell library, typical corner, estimates after
# placement and timing repair: no clock tree, no routing. Use the numbers to compare designs with each other only, not with a chip.
# usage: synth/flow.sh LISTFILE    lines: NAME KIND n p x w c ew J S CUTS TARGET_NS [a|b]    KIND plain|flag|loss|peak|up, with +sub (stored operands, subnormals kept) or +zero (read as 0), upx+sub (also infinity and NaN), upc+sub (subnormals, infinity and NaN refused); NAME ending in _fix: fixed adder rows (csa.py); CUTS e.g. 0.33,0.62 or - for S=1
#   recipe a: Yosys default mapping. recipe b: gates are also sized for the target. Output: one line per run with the delay reached and the area.
# needs: lake build emit, Yosys, Icarus Verilog, OpenROAD, and PDK=folder of the Nangate45 platform (lib/, lef/, make_tracks.tcl, setRC.tcl). JOBS = parallel runs.
H=$(cd "$(dirname "$0")" && pwd); export H EM=$H/../.lake/build/bin/emit P=${PDK:?set PDK to the Nangate45 folder}; L=$(realpath "$1")
# a setting that is too small gives wrong circuits, one that is too large makes a design look bigger than it is: stop on either
python3 $H/check_params.py "$L" || exit 1
T=$(mktemp -d); cd $T
one(){ set -- $1; N=$1; K=$2; S=${10}; C=${11}; PER=${12}; RE=${13:-a}; D=${N}_S${S}_c${C}_p$PER$RE; CO=; [ $RE = b ] && { printf 'set_driving_cell BUF_X1\nset_load 10.0 [all_outputs]\n' > $D.constr; CO="-constr $D.constr"; }; LIB=$P/lib/NangateOpenCellLibrary_typical.lib; EK=${K/plain/flag}
 $EM comb $EK comb $3 $4 $5 $6 $7 $8 $9 > $D.c.v; NA=; START=
 case $N in *_fix) python3 $H/csa.py $D.c.v all > $D.f.v && mv $D.f.v $D.c.v; NA='-noalumacc -noshare';; esac   # sums as rows of full adders, not rearranged by Yosys
 case $K in up+sub|upx+sub|upc+sub) START=126;; esac   # exponent in the register after a reset
 START=$START python3 $H/pipe.py $D.c.v $K $S $C unit > $D.v || { echo "SYN3 $D ERROR pipe"; return; }
 python3 $H/no_x.py $D.v > $D.nox || { echo "SYN3 $D ERROR undefined value: $(tail -1 $D.nox)"; return; }
 PS=$(python3 -c "print(int(float('$PER')*1000))"); t0=$(date +%s)
 timeout 20m yosys -q -p "read_verilog $D.v; synth -flatten $NA -top top; dfflibmap -liberty $LIB; abc -liberty $LIB -D $PS $CO; setundef -zero; hilomap -hicell LOGIC1_X1 Z -locell LOGIC0_X1 Z; splitnets; opt_clean -purge; tee -o $D.stat stat -liberty $LIB; write_verilog -noattr -noexpr -nohex -nodec $D.net.v" > $D.ylog 2>&1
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
 echo "SYN3 $N S $S cuts $C target $PER recipe $RE | $(head -1 $D.v | grep -oE 'register bits=.*') | dffs $(grep -c DFF $D.net.v) | $(awk -v p=$PER '/^REPAIRED/{s=$2*1e9} /esign area/{a=$3} END{printf "slack %.4f delay %.3f area %s",s,p-s,a}' $D.olog) | $(( $(date +%s)-t0 )) s exit $rc $(grep -hE 'ERROR' $D.ylog $D.olog | head -1 | cut -c1-160)"; }
export -f one; xargs -P ${JOBS:-4} -I{} bash -c 'one "{}"' < "$L"; echo "files in $T"
