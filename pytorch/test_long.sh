#!/bin/bash
# Tests of long texts: new softmax, kept weights, recorded texts, joined kernels, the 14,777 records. usage: test_long.sh TEXT PART...    PART: soft keep whole0.6B whole1.7B text0.6B text1.7B bits0.6B bits1.7B
set -uo pipefail; t=$1; shift; export PIP_BREAK_SYSTEM_PACKAGES=1 PYTHONWARNINGS=ignore TRANSFORMERS_VERBOSITY=error CSPEC_ANY=1 CSPEC_FAST=1 CSPEC_SAME=all CSPEC_ATTENTION=2 CSPEC_DIR=${CSPEC_DIR:-/tmp/cspec}; mkdir -p "$CSPEC_DIR"; bad=0
python3 -c 'import torch; assert torch.version.hip' 2> /dev/null || python3 -c 'import nvidia.cuda_nvrtc' 2> /dev/null || pip install -q nvidia-cuda-nvrtc-cu12 2>&1 | tail -1
v=$(python3 -c 'import torch; print(torch.__version__.split("+")[0])'); echo "TORCH $v"; [ "$v" = 2.8.0 ] || { echo "PyTorch $v: the records were made with PyTorch 2.8.0, and another version traces other operations (pip install torch==2.8.0)"; echo "NEW_LONG FAILED"; exit 3; }
! pip show -q torchvision 2> /dev/null || python3 -c 'import torchvision' 2> /dev/null || { echo "torchvision does not fit PyTorch $v, and transformers imports it: remove it (pip uninstall torchvision torchaudio) or install the one made for this PyTorch"; echo "NEW_LONG FAILED"; exit 3; }
[ "$(python3 -c 'import transformers; print(transformers.__version__)')" = 4.57.1 ] || pip install -q transformers==4.57.1 2>&1 | tail -1      # the records were made with it; another version has other operations
echo "CODE $(cat same.py cspec.py replay.py whole.py joined.py test_whole.py bits.py test_soft_worst.py test_keep.py test_text.py | sha256sum | cut -c1-16)"
end() { echo "PART $1 EXIT $2"; [ "$2" = 0 ] || bad=1; }; F='Warning|warn|dispatch key|previous kernel|new kernel|self.m.impl|Loading checkpoint|^ *$'
for p in "$@"; do case $p in
 soft) python3 test_soft.py 2>&1 | grep --line-buffered -vE "$F"; end soft_kinds ${PIPESTATUS[0]}; python3 test_soft_worst.py 2>&1 | grep --line-buffered -vE "$F"; end soft_worst ${PIPESTATUS[0]};;
 keep) python3 test_keep.py 2>&1 | grep --line-buffered -vE "$F"; end keep ${PIPESTATUS[0]};;
 whole*) python3 test_whole.py Qwen/Qwen3-${p#whole} "$t" attack bits time split 2>&1 | grep --line-buffered -vE "$F|absl|cpu_feature|port.cc|To enable the|USDT"; end $p ${PIPESTATUS[0]};;
 text*) python3 test_text.py Qwen/Qwen3-${p#text} "$t" 2>&1 | grep --line-buffered -vE "$F"; end $p ${PIPESTATUS[0]};;
 bits*) m=${p#bits}; for a in 1 2; do CSPEC_ATTENTION=$a python3 bits.py Qwen/Qwen3-$m cuda "$CSPEC_DIR/got$m$a.json" 2>&1 | grep -E "^BITS (Q|t.*kens|FAIL|left)|Error|^SETTING" | cut -c1-500; r=${PIPESTATUS[0]}; [ $r = 0 ] && { python3 records.py $m $a "$CSPEC_DIR/got$m$a.json"; r=$?; }
   end "$p attention $a" $r; done;;
esac; done
[ $bad = 0 ] && echo "NEW_LONG ALL PASSED" || echo "NEW_LONG FAILED"; exit $bad
