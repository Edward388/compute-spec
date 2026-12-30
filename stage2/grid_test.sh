#!/bin/bash
# Verilog of the tile against Lean, clock by clock, and circuits broken on purpose. usage: stage2/grid_test.sh R C T, from the repository's folder; needs Icarus Verilog, Python 3 and the printer (lake build emit)
export W=$PWD G=$PWD/stage2 PYTHONDONTWRITEBYTECODE=1 EM=${EM:-$PWD/.lake/build/bin/emit}; [ -x $EM ] || { echo "GRID FAIL no printer: lake build emit"; exit 1; }; T0=$(mktemp -d); cp $W/synth/csa.py $W/synth/no_x.py $W/stage2/*.py $T0/; export G=$T0; cd $T0; read R C T <<< "${1:-2} ${2:-2} ${3:-900}"; export R C T
NB=17
make(){ N=$1; shift; set -- $@; S=$1 n=$2 p=$3 x=$4 w=$5 c=$6 ew=$7 J=$8 cut=$9 st=${10} lim=${11}; mkdir -p $N; cd $N; echo "$@" > par
 $EM comb upx+sub comb $n $p $x $w $c $ew $J > v.v; python3 $G/csa.py v.v all > fix.v; START=$st python3 $G/pipe.py fix.v upx+sub $S $cut cell > cell.v || echo "GRID $N FAIL pipe"; $EM tile $R $C $S $n $p $x $w $ew $lim > grid.v
 echo "GRID $N circuit files: cell.v $(sha256sum cell.v | cut -c1-16) grid.v $(sha256sum grid.v | cut -c1-16)"; cat cell.v grid.v > all.v; echo "GRID $N $(python3 $G/no_x.py all.v tile 2>&1 | tail -1)"; python3 $G/grid_test.py bench $R $C $S $n $p $x $w $ew $lim > tb.v
 for q in $(seq $NB); do mkdir -p b$q; cp cell.v grid.v b$q/; done; b=$((n*(p+x)))
 # b1 the row operands of one cell come one clock late
 sed -i "s/^  wire \[$b:0\] a1_1;/  reg [$b:0] lt; always @(posedge clk) lt <= a1_0;\n&/; /^  pe c1_1(/s/(a1_0\[/(lt[/g" b1/grid.v
 # b2 the column operands of two cells exchanged; b3 one cell takes its row operands past the register of its neighbour
 sed -i "/^  pe c1_0(/s/(b0_0\[/(XX[/g; /^  pe c1_1(/s/(b0_1\[/(b0_0[/g; s/(XX\[/(b0_1[/g" b2/grid.v; sed -i "/^  pe c1_1(/s/(a1_0\[/(ia1[/g" b3/grid.v
 # a new matrix does not start from the beginning, in one register only: b4 significand, b5 flag
 sed -i "/<= (rst | last_s/{/) rm <=/s/(rst | last_s[0-9]*)/(rst)/}" b4/cell.v; sed -i "/<= (rst | last_s/{/) rf <=/s/(rst | last_s[0-9]*)/(rst)/}" b5/cell.v
 # b6 lowest bit of one adder row lost; b7 the scale starts one too high; b8 the mark reaches one cell a clock early; b9 the second register does not wait for the mark
 awk '!d && / \^ /{sub(/= /,"= (");sub(/;$/,") \\& ~1;");d=1}{print}' cell.v > b6/cell.v; sed -i "/) re <=/s/$ew'd$st/$ew'd$((st+1))/" b7/cell.v; sed -i "/^  pe c0_1(/s/i_last(a0_0\[/i_last(ia0[/" b8/grid.v; sed -i "/) held_$((S-1)) <=/s/last_s[0-9]* ?/1'd1 ?/" b9/cell.v
 # b10 one row is not set to zero in clocks that are not valid; b11 the counter does not start again; b12 the counter counts the pauses; b13 the counter does not stop at the limit
 sed -i "/^  wire \[$b:0\] a1_0 = /s/wa1 & {$b{on}}/wa1/" b10/grid.v; sed -i "/) c0 <=/s/(rst | [a-z0-9]*)/(rst)/" b11/grid.v; sed -i "/ up = /s/valid & //" b12/grid.v; sed -i "/ up = /s/ & (c0 <= [0-9]*'d[0-9]*)//" b13/grid.v
 # b14 the reset counter runs out much too early; b15 done is not held back while the tile is not ready; b16 done comes one clock early for one cell
 sed -i "/ fl <= rst/s/rst ? \([0-9]*\)'d[0-9]*/rst ? \1'd1/" b14/grid.v; sed -i "/^  assign done = /s/ & {[0-9]*{ready}}//" b15/grid.v; sed -i "/^  assign done = /s/dn\[$S\]}/dn[$((S-1))]}/" b16/grid.v
 # b17 the reset forgets one register
 sed -i "/^  always @(posedge clk) rm <=/s/(rst | \(last_s[0-9]*\))/(\1)/" b17/cell.v
 for q in $(seq $NB); do cmp -s cell.v b$q/cell.v && cmp -s grid.v b$q/grid.v && echo "GRID $N b$q FAIL nothing broken"; done; cd ..; }
ref(){ N=$1; kd=$2; sd=$3; read -r S n p x w c ew J cut st lim < $N/par; D=$N/ref_$kd$sd; mkdir -p $D; cd $D; python3 $G/grid_test.py stim $kd $sd $T $R $C $S $n $p $x $lim > stim.txt; $EM tilelines $R $C $S $n $p $x $w $c $ew $J $st $lim < stim.txt > lean.txt; echo "GRID $N $kd $sd reference by Lean: clocks $(wc -l < lean.txt) of $(wc -l < stim.txt)"; }
one(){ N=$1; kd=$2; sd=$3; q=$4; read -r S n p x w c ew J cut st lim < $N/par; D=$N/r${kd}${sd}_$q; mkdir -p $D; cd $D; cp ../ref_$kd$sd/* .; V=..; [ $q = ok ] || V=../$q; w8=$([ $q = ok ] && echo same || echo broken); L=$(wc -l < stim.txt)
 cat $V/grid.v $V/cell.v > c.v; [ $sd = 1 ] && pw=random || pw=undefined; [ $pw = random ] && { python3 $G/grid_test.py power c.v 7 > c2.v 2> n.txt; mv c2.v c.v; pw="random($(cat n.txt) registers)"; }
 iverilog -g2005-sv -o sim ../tb.v c.v 2> err.txt && ./sim > sim.txt || head -3 err.txt; python3 $G/grid_test.py compare lean.txt sim.txt $R $C $L "$N ${R}x$C $kd $sd $q power-on $pw" $w8
 [ $kd = twin ] && [ $q = ok ] && python3 $G/grid_test.py twin sim.txt "$N ${R}x$C $kd $sd $q power-on $pw" $w8
 case $kd$q in matok|twinok|matb1|matb2|matb4) python3 $G/grid_test.py exact sim.txt $R $C $S $n $p $x $w $ew $lim "$N ${R}x$C $kd $sd $q" $w8;; esac; }
count(){ python3 $G/grid_test.py steps $1 $2 > tbs$1_$2.v; $EM tile 1 1 $1 8 8 8 38 10 $2 > ts$1_$2.v; python3 - ts$1_$2.v <<'P' > s$1_$2.v
import sys; t=open(sys.argv[1]).read(); print(t[:t.index("endmodule")+9])
P
 iverilog -g2005-sv -o cs$1_$2 tbs$1_$2.v s$1_$2.v && ./cs$1_$2 | grep COUNT; }
export -f make ref one count
for z in 'bf16_S2 2 8 8 8 38 4 10 2 .53 126 131072' 'bf16_S2_limit6 2 8 8 8 38 4 10 2 .53 126 6' 'bf16_S1 1 8 8 8 38 4 10 2 - 126 6' 'bf16_S3 3 8 8 8 38 4 10 2 .4,.66 126 6' 'small_S2 2 2 3 3 9 2 5 1 .53 2 6'; do (make $z) & done; wait; date
for N in bf16_S2 bf16_S2_limit6 bf16_S1 bf16_S3 small_S2; do for k in any mat twin; do for s in 1 2; do echo $N $k $s ok; done; done; done > jobs; for N in bf16_S2_limit6 small_S2; do for q in $(seq $NB); do echo $N mat 1 b$q; done; done >> jobs; for N in bf16_S2_limit6 small_S2; do echo $N twin 1 b17; done >> jobs
cut -d' ' -f1-3 jobs | sort -u | xargs -P 24 -L 1 bash -c 'ref $0 $1 $2'; date; xargs -P 22 -L 1 bash -c 'one $0 $1 $2 $3' < jobs | sort & count 2 131072 & count 3 131072 & count 2 6 & wait; echo "GRID runs $(wc -l < jobs)"; echo GRID_DONE; date; rm -rf $T0
