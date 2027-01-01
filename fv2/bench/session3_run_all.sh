#!/bin/bash
# Runs ON the MI300X inside AMD's image: the int8 race, session 3. 64: R measured (bench_r.py: 8 texts in one pass, bits first, then all, products alone and where the time goes); 61: the kernel changes one at a time (bench_int8.py kernels); 63: the line with TunableOp (the fastest PyTorch).
# A step that fails does not stop the others. A step that is done is not done again after a restart. LIMIT: minutes for everything; after that nothing new begins and the running step is ended.
cd "$(dirname "$0")"; K=$PWD; LIMIT=${LIMIT:-120}; mkdir -p out done tmp; [ -f done/began ] || date +%s > done/began; END=$(($(cat done/began) + LIMIT * 60));
export PYTHONNOUSERSITE=1 PYTHONDONTWRITEBYTECODE=1 PYTHONWARNINGS=ignore TRANSFORMERS_VERBOSITY=error HF_HUB_DISABLE_PROGRESS_BARS=1 CSPEC_DIR=$K/tmp HF_HOME=$K/hf OMP_NUM_THREADS=${OMP_NUM_THREADS:-16}; unset HF_HUB_OFFLINE
pack(){ tar czf results.tgz out; sha256sum results.tgz > results.sha256; }      # also when it stops early: the Mac fetches both
now(){ echo $(($(date +%s) - $(cat done/began))); }
say(){ echo "[$(now) s] $*" | tee -a out/progress.txt; }
J="${PYTHON:-python3} $K/judge.py $K/out"      # the verdict: judge.py with the table steps.txt, never the exit code alone
# step NAME LIMIT COMMAND      ONLY="names": only these (for tests; the others then stand as not run, so the whole never counts as passed)
step(){ local n=$1 lim=$2; shift 2; case " ${ONLY:-$n} " in *" $n "*) ;; *) return 0;; esac; [ -f done/$n ] && { say "$n: done before"; return 0; }; local left=$((END - $(date +%s))) t=$(date +%s); [ $left -lt 20 ] && { say "$n: not run, time limit of $LIMIT minutes"; return 1; }; [ $lim -gt $left ] && lim=$left
  echo "$n began" >> out/exits.txt; (cd pytorch; timeout $lim "$@") > out/$n.txt 2>&1; echo "$n $?" >> out/exits.txt; local v r; v=$($J $n); r=$?; say "$v | $(($(date +%s) - t)) s"; [ $r = 0 ] && case "$v" in *": passed"*) touch done/$n;; esac; return $r; }
end(){ local v r; v=$($J); r=$?; echo "$v" | tee out/verdict.txt; say "END. $*$(echo "$v" | tail -1)"; pack; echo RUN_DONE; return $r; }      # also when it stops early
# 1 the machine and the fixed versions. Inside AMD's image PyTorch is there already (TORCH: its version); INDEX: a rehearsal elsewhere, with PyTorch from that index
if [ -n "${INDEX:-}" ]; then WANT=2.8.0+$(basename $INDEX); else WANT=$(cat TORCH); fi
if [ ! -f done/install ]; then t=$(now)
  if [ -z "${INDEX:-}" ]; then mkdir -p venv/bin; printf '#!/bin/bash\nexec env PYTHONPATH=%s/site python3 "$@"\n' "$K" > venv/bin/python; chmod +x venv/bin/python; pip install -q --no-cache-dir --root-user-action=ignore --target site transformers==4.57.1 torchao==0.13.0 > out/pip.txt 2>&1 && venv/bin/python -c 'import numpy, safetensors, tokenizers, torch, transformers; print(*(f"{m.__name__}=={m.__version__}" for m in (numpy, safetensors, tokenizers, torch, transformers)), sep="\n")' > out/versions.txt 2>> out/pip.txt && echo "install 0" >> out/exits.txt && touch done/install; else
  ${PYTHON:-python3} -m venv venv && venv/bin/pip install -q --no-cache-dir "torch==$WANT" --index-url $INDEX > out/pip.txt 2>&1 && venv/bin/pip install -q --no-cache-dir transformers==4.57.1 numpy >> out/pip.txt 2>&1 && venv/bin/pip freeze 2> /dev/null | grep -iE '^(torch|transformers|numpy|tokenizers|safetensors)=' > out/versions.txt && echo "install 0" >> out/exits.txt && touch done/install; fi
  [ -f done/install ] || { echo "install 1" >> out/exits.txt; say "INSTALL FAILED: $(tail -1 out/pip.txt | cut -c1-200)"; end "STOPPED EARLY. "; exit 2; }
  say "install: PASS, $(($(now) - t)) s"; fi
PY=$K/venv/bin/python
M=Qwen/Qwen3-1.7B
step 64_r 600 env CSPEC_SAME=all CSPEC_ANY=1 CSPEC_FAST=1 CSPEC_ATTENTION=1 $PY bench_r.py $M $K/text.txt 10
step 61_kernels 420 $PY bench_int8.py kernels
step 63_line_tunableop 420 env PYTORCH_TUNABLEOP_ENABLED=1 PYTORCH_TUNABLEOP_TUNING=1 PYTORCH_TUNABLEOP_FILENAME=$K/out/tunableop_results.csv $PY bench_int8.py line $K/text.txt 7
end
