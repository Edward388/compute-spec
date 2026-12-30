#!/bin/bash
# Equivalence check for sizes that are too large to try all inputs, such as bf16: the printed Verilog of one step against the reference text, in which
# every width of `natOps` is written out (second printer in Emit.lean). Two independent ways:
#   lines: both texts have the same wires, operands and outputs (checked by lines.py). Every form of line is proved equal by SAT (Yosys), multipliers on all inputs.
#   whole: multipliers on all inputs (Icarus); the products then become inputs shared by both circuits, and ABC's cec compares everything else at once.
# Outcomes: NO_DIFFERING_INPUT, DIFFERENT, TIMEOUT, UNDECIDED. Only the first is a pass.
# usage: check/equivalence.sh lines|whole ok|broken KIND n p x w c ew J     bf16: flag 8 8 8 36 4 10 5 (window 36), loss 8 8 8 24 4 10 4
# needs: lake build emit, Yosys with ABC, Icarus Verilog, python3
H=$(cd "$(dirname "$0")" && pwd); EM=$H/../.lake/build/bin/emit; export LIM=${LIM:-900}; [ $# = 10 ] || { sed -n '2,9p' "$0"; exit 1; }
WAY=$1 B=$2 K=$3; shift 3; T=$(mktemp -d); cd $T; $EM comb $K gate $* > g.v && $EM ref $K gold $* > r.v || exit 1
f(){ v=$1; case $v in *_mul.v) iverilog -g2012 -o $v.sim $v ${v%.v}.tb; m=$(vvp -n $v.sim | grep compared); echo "$m" | awk '{exit !($2==$5 && $8==0)}' && R=NO_DIFFERING_INPUT || R=DIFFERENT; R="$R $m";;
 *) timeout $LIM yosys -p "read_verilog $v; proc; miter -equiv -flatten gold gate m; hierarchy -top m; opt -full m; sat -verify -tempinduct -prove trigger 0 m" > $v.log 2>&1; rc=$?
  if [ $rc = 124 ]; then R=TIMEOUT; elif grep -qE "SUCCESS!|Q\.E\.D" $v.log && [ $rc = 0 ]; then R=NO_DIFFERING_INPUT; elif grep -qE "model found.*FAIL|proof did fail|Reached maximum" $v.log; then R=DIFFERENT; else R=UNDECIDED; fi;; esac
 echo "$R | $(head -1 $v)" > $v.res; }
export -f f
if [ $WAY = lines ]; then I=$(python3 $H/lines.py g.v r.v d $([ $B = broken ] && echo broken)) || { echo "RESULT FAIL"; exit 1; }
 ls d/*.v | xargs -P ${JOBS:-4} -I{} bash -c 'f {}'; n=$(ls d/*.v | wc -l); ok=$(cat d/*.res | grep -c ^NO_DIFFERING_INPUT); grep -hv "^NO_DIFFERING_INPUT |" d/*.res; echo "$I | NO_DIFFERING_INPUT $ok of $((n))"; [ $ok -eq $n ] && echo "RESULT PASS" || echo "RESULT FAIL"
else python3 $H/cut.py g.v r.v $2 $1 $B && cp g.v.mul mul.v && iverilog -g2012 -o mul.sim mul.v || { echo "RESULT FAIL"; exit 1; }
 M=$(vvp -n mul.sim | grep MUL); cp g.v.cut gc.v; cp r.v.cut rc.v; [ "$(grep -E '^  (in|out)put' gc.v)" = "$(grep -E '^  (in|out)put' rc.v)" ] || { echo "ports differ"; echo "RESULT FAIL"; exit 1; }
 yosys -q -p "read_verilog rc.v; synth -flatten -top gold; aigmap; write_aiger gold.aig" > y1 2>&1; yosys -q -p "read_verilog gc.v; synth -flatten -top gate; aigmap; write_aiger gate.aig" > y2 2>&1
 # bits really compared, counted on both sides, against the number the formats ask for: inputs = 2n operands + registers + n products, outputs = registers
 RB=$($EM fields $K $4 $6 | awk '{s+=$2} END{print s}'); WI=$((2*$1*(1+$2+$3)+RB+2*$1*$2)); CG=$(head -1 gate.aig | tr -d '\0' | awk '{print $3,$5}'); CR=$(head -1 gold.aig | tr -d '\0' | awk '{print $3,$5}')
 echo "inputs and outputs compared: printed $CG, reference $CR, expected $WI $RB"; [ "$CG" = "$WI $RB" ] && [ "$CR" = "$WI $RB" ] || { echo "not all bits were compared"; echo "RESULT FAIL"; exit 1; }
 timeout $LIM yosys-abc -c "cec gold.aig gate.aig" > abc.log 2>&1; rc=$?; if [ $rc = 124 ]; then R=TIMEOUT; elif grep -q "NOT EQUIVALENT" abc.log; then R=DIFFERENT; elif grep -q "are equivalent" abc.log; then R=NO_DIFFERING_INPUT; else R=UNDECIDED; fi
 echo "$M | rest: $R"; echo "$M" | awk '{exit !($3==$6 && $9==0)}' && [ $R = NO_DIFFERING_INPUT ] && echo "RESULT PASS" || echo "RESULT FAIL"; fi
rm -r $T
