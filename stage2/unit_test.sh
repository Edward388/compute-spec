#!/bin/bash
# The unit with one output circuit (KC/Whole.lean): Verilog against Lean clock by clock, printed answers against exact arithmetic, circuits broken on purpose. usage, from the repository's folder: stage2/unit_test.sh [CLOCKS]
# needs Icarus Verilog, Python 3 and the printer (lake build emit)
export W=$PWD G=$PWD/stage2 PYTHONDONTWRITEBYTECODE=1 EM=${EM:-$PWD/.lake/build/bin/emit} T=${1:-750}; [ -x $EM ] || { echo "UNIT FAIL no printer: lake build emit"; exit 1; }; CSA=$W/synth/csa.py NOX=$W/synth/no_x.py; [ -f $CSA ] || { CSA=$G/csa.py; NOX=$G/no_x.py; }; export CSA NOX; T0=$(mktemp -d); cd $T0
make(){ N=$1 R=$2 C=$3 S=$4 cut=$5 lim=$6; mkdir -p $N/ok; cd $N; echo "$R $C $S $lim" > par
 $EM comb upx+sub comb 8 8 8 38 4 10 2 > v.v; python3 $CSA v.v all > fix.v; START=126 python3 $G/pipe.py fix.v upx+sub $S $cut cell > cell.v || echo "UNIT $N FAIL pipe"; $EM whole $R $C $S 8 8 8 38 10 $lim > ok/whole.v; cat cell.v ok/whole.v > all.v
 echo "UNIT $N circuit: cells $(sha256sum cell.v | cut -c1-16), the rest $(sha256sum ok/whole.v | cut -c1-16) | $(python3 $NOX all.v whole 2>&1 | tail -1)"; python3 $G/unit_test.py bench $R $C $S $lim > tb.v
 for q in $(seq 12); do mkdir -p b$q; cp ok/whole.v b$q/; done; o=b
 sed -i 's/hc[0-9]*\[/count[/g' b1/whole.v                                                  # b1 the number of steps is not delayed
 sed -i 's/bad <= ready & (bad | wrong)/bad <= 1'"'"'d0/' b2/whole.v                        # b2 nobody notices a last step that comes too early
 sed -i 's/hc[0-9]*\[/count[/g; s/bad <= ready & (bad | wrong)/bad <= 1'"'"'d0/' b3/whole.v # b3 both
 sed -i 's/bad <= ready & (bad | wrong)/bad <= ready \& wrong/' b4/whole.v                  # b4 the warning does not stay
 sed -i 's/^  always @(posedge clk) o_T <= /  reg [31:0] lt; always @(posedge clk) o_T <= lt; always @(posedge clk) lt <= /' b5/whole.v     # b5 the number of steps one clock later than its sum
 sed -i 's/^  always @(posedge clk) o_n <= /  reg [31:0] ln; always @(posedge clk) o_n <= ln; always @(posedge clk) ln <= /' b6/whole.v     # b6 the number of the result one clock late
 sed -i 's/q <= ~ready ? 8.d0 : (idle & last) ? q + 8.d1 : q/q <= 8'"'"'d1/' b7/whole.v    # b7 matrices are not counted
 sed -i 's/at_1 = (n_ == \(.*\)d1)/at_1 = (n_ == \1d0)/' b8/whole.v                         # b8 result 0 is mixed with result 1
 sed -i "s/scan = (cnt >= \([0-9]*\)'d$((2*S)))/scan = (cnt >= \1'd$((2*S-1)))/; s/cnt - \([0-9]*\)'d$((2*S)) :/cnt - \1'd$((2*S-1)) :/" b9/whole.v          # b9 reading begins one clock early
 sed -i 's/ | o_bad)/)/' b10/whole.v                                                        # b10 the warning does not reach the printed answer
 sed -i "s/(o_T > [0-9]*'d[0-9]*) | //" b11/whole.v                                         # b11 too many steps are not reported
 sed -i 's/(idle & last) ? q + /(last \& (ph == 0)) ? q + /' b12/whole.v                            # b12 marks that come too early are counted as matrices
 for q in $(seq 12); do cmp -s ok/whole.v b$q/whole.v && echo "UNIT $N b$q FAIL nothing broken"; done; cd ..; }
ref(){ N=$1 k=$2 s=$3; read -r R C S lim < $N/par; D=$N/ref_$k$s; mkdir -p $D; cd $D; python3 $G/unit_test.py stim $k $s $T $R $C $S $lim > stim.txt; $EM tilelines $R $C $S 8 8 8 38 4 10 2 126 $lim < stim.txt > tile.txt; paste -d' ' stim.txt tile.txt | $EM wholelines $R $C $S 38 10 $lim > lean.txt; }
one(){ N=$1 k=$2 s=$3 q=$4 w=$5; read -r R C S lim < $N/par; D=$N/r_$k${s}_$q; mkdir -p $D; cd $D; ln -s ../ref_$k$s/* .; cat ../$q/whole.v ../cell.v > c.v;
 iverilog -g2005-sv -o sim ../tb.v c.v 2> err.txt && ./sim > sim.txt || head -3 err.txt; python3 $G/unit_test.py check stim.txt lean.txt sim.txt $R $C $S $lim "$N $k $s $q" $w; }
export -f make ref one; date
for z in '4x4_S2 4 4 2 .53 131072' '4x4_S2_limit6 4 4 2 .53 6' '2x2_S1 2 2 1 - 6' '2x3_S3 2 3 3 .4,.66 6'; do (make $z) & done; wait; date
for N in 4x4_S2 4x4_S2_limit6 2x2_S1 2x3_S3; do for k in polite mixed wild rude; do for s in 1 2 3; do echo $N $k $s ok same; done; done; done > jobs
# Broken circuits, all with all four kinds of input. Fixed before the runs: which one has to be noticed where. With polite inputs the warning never comes on, so b2, b4, b10 (no proper warning) and b12 act like the right circuit there.
for q in $(seq 12); do for k in polite mixed wild rude; do w=may; [ $k = rude ] && w=must; [ $k = polite ] && [[ ! " 2 4 10 12 " =~ " $q " ]] && w=must; [ $k = mixed ] && [[ " 2 4 10 12 " =~ " $q " ]] && w=must; echo 4x4_S2_limit6 $k 1 b$q $w; done; done >> jobs
cut -d' ' -f1-3 jobs | sort -u | xargs -P ${JOBS:-24} -L 1 bash -c 'ref $0 $1 $2'; date; xargs -P ${JOBS:-24} -L 1 bash -c 'one $0 $1 $2 $3 $4' < jobs | sort -V; echo "UNIT runs expected $(wc -l < jobs)"; echo UNIT_DONE; date; rm -rf $T0
