#!/bin/bash
# After placement: clock tree, global and detailed routing (OpenROAD, Nangate45, no power grid), then: are the gates still the same function? Compared with the netlist before this step by the same tool as in hier.sh.
# usage: route.sh flat NAME...   circuits of the table (synthesized without borders), wherever synth3.sh left them in tmp/syn3_*
#        route.sh HIERJOB NAME...   NAME as printed by hier.sh; reads tmp/hier_HIERJOB/NAME.fin.v and NAME.regs
W=$PWD; export W HOME=$W/tmp PATH=$W/eda/bin:$PATH P=$W/pdk/nangate45 LIM=${LIM:-300} MODE=$1 SRC=$W/tmp/hier_$1; shift; T=$W/tmp/route_$$; export T; mkdir -p $T; cd $T; hostname; date; openroad -version | head -1; ls $P $P/lef | tr '\n' ' '; echo
eval "$(sed -n '/^cecv()/,/^export -f cecv/p' $W/design/hier.sh)"
r(){ D=$1; mkdir -p "$T/$D" && cd "$T/$D" || { echo "ROUTE $D | no folder"; return; }; LIB=$P/lib/NangateOpenCellLibrary_typical.lib; PER=$(echo $D | sed -E 's/.*_p([0-9.]+)[ab]_.*/\1/'); if [ $MODE = flat ]; then s=$(ls ${FROM:-$W/tmp/syn3_*}/$D.fin.v 2>/dev/null | tail -1); s=${s%/*}; [ -n "$s" ] || { echo "ROUTE $D | not found"; return; }; PER=$(echo $D | sed -E 's/.*_p([0-9.]+)[ab]$/\1/'); cp "$s/$D.fin.v" "$s/$D.net.v" "$s/$D.v" "$s/$D.olog" .
  python3 -c "import re,sys
for w,n in sorted(set(re.findall(r'reg \[(\d+):0\] (\w+)',open(sys.argv[1]).read()))): print(n,int(w)+1)" $D.v > $D.regs; else cp "$SRC/$D.fin.v" "$SRC/$D.regs" .; fi
 cat > $D.r.tcl <<TCL
read_lef $P/lef/NangateOpenCellLibrary.tech.lef
read_lef $P/lef/NangateOpenCellLibrary.macro.mod.lef
read_liberty $LIB
read_verilog $D.fin.v
link_design top
create_clock -name clk -period $PER [get_ports clk]
initialize_floorplan -utilization 40 -aspect_ratio 1 -core_space 2 -site FreePDK45_38x28_10R_NP_162NW_34O
source $P/make_tracks.tcl
place_pins -hor_layers metal3 -ver_layers metal2
source $P/setRC.tcl
set_wire_rc -signal -layer metal3
set_wire_rc -clock -layer metal6
global_placement -density 0.6
detailed_placement
clock_tree_synthesis -buf_list "CLKBUF_X3" -root_buf CLKBUF_X3
set_propagated_clock [all_clocks]
estimate_parasitics -placement
repair_timing -setup
detailed_placement
set_routing_layers -signal metal2-metal10 -clock metal3-metal10
global_route -allow_congestion -guide_file $D.guide
estimate_parasitics -global_routing
puts "GUIDES"
puts "ROUTED [sta::worst_slack_cmd max]"
foreach e [find_timing_paths -path_delay max -from [all_registers -clock_pins] -to [all_registers -data_pins]] { puts "REGREG [get_property \$e slack]" }
report_design_area
write_db $D.gr.odb
exit
TCL
 cat > $D.d.tcl <<TCL
read_db $D.gr.odb
read_guides $D.guide
filler_placement "FILLCELL_X1 FILLCELL_X2 FILLCELL_X4 FILLCELL_X8 FILLCELL_X16 FILLCELL_X32"
detailed_route -output_drc $D.drc -verbose 0
write_verilog $D.rt.v
report_design_area
puts "ROUTE_END"
exit
TCL
 t0=$(date +%s); timeout 25m openroad -threads 4 -no_init -exit $D.r.tcl > $D.rlog 2>&1; timeout 25m openroad -threads 4 -no_init -exit $D.d.tcl >> $D.rlog 2>&1; rc=$?   # two runs: the guides must be written out completely before they are read
 echo "ROUTE $D | exit $rc $(grep -c ROUTE_END $D.rlog) | $(awk -v p=$PER '/^REGREG/{s=$2;f=1} /esign area/&&!a{a=$3} END{if(f)printf "register to register, wires from global routes %.3f ns area %s at %.2f",p-s,a,(p-s)*a/1000; else printf "no time"}' $D.rlog) | rule violations left: $([ -f $D.drc ] && grep -c 'violation type' $D.drc || echo 'router did not finish') | clock buffers $(grep -c 'CLKBUF_X3 clkbuf' $D.rt.v 2>/dev/null) | $(( $(date +%s)-t0 )) s $(grep -m1 ERROR $D.rlog | cut -c1-160)"; [ -s $D.rt.v ] || return
 RG=$(awk '{print $1}' $D.regs); KEEP="rename -hide w:*"; for q in $RG; do KEEP="$KEEP w:$q %d w:$q?[0123456789]* %d"; done
 L="read_liberty -ignore_miss_func $LIB"; HOLD="setattr -set keep 1"; for q in $RG; do HOLD="$HOLD w:$q %u w:$q?[0123456789]* %u"; done; HOLD=$(echo "$HOLD" | sed -E 's/^(setattr -set keep 1 w:[^ ]+) %u/\1/'); CUT="proc; flatten; $HOLD; opt_clean; simplemap t:\$dff; splitnets -ports; $KEEP; expose -dff -evert-dff; opt_clean"
 sed -E '/^ *(FILLCELL|TAPCELL)_X[0-9]+ .*;$/d' $D.rt.v > $D.rf.v   # empty cells without pins
 echo "HIER_D $D | before against after clock tree and routing: $(cecv "$L; read_verilog $D.fin.v; hierarchy -top top; $CUT" "$L; read_verilog $D.rf.v; hierarchy -top top; $CUT" $D.D $D.regs)"; }
export -f r; printf '%s\n' "$@" | xargs -P 4 -I{} bash -c 'r "{}"'; echo ROUTE_DONE; date
