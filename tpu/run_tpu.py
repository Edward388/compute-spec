"""Whole-number kernels and the unchanged Qwen3-0.6B on the chip that JAX finds. One stage per call, each judged by its result line; the log of each is kept, so a broken session goes on with the stages that are left.
usage: run_tpu.py ASKED STAGE...      ASKED: v6e-1 v5e-1 cpu    STAGE: install chip ops whole funs text0 text0b text1 .. text7      (text0b: attention version 2; text0w, text0bw: the model also writes on; 17text0 ...: Qwen3-1.7B, and get17 fetches it)\nops: each kernel in a process of its own, at most 5 minutes; one that takes longer is written down, left out, and done by the same whole numbers on the CPU afterwards"""
import glob, hashlib, json, os, re, subprocess, sys, time
ASKED, STAGES = sys.argv[1], sys.argv[2:]; W = os.path.abspath("."); K = W + "/kit/pytorch"; O = W + "/out"; os.makedirs(O, exist_ok=True); LIB = W + "/lib"; os.makedirs(LIB, exist_ok=True); PY = W + "/venv/bin/python"; REV = "c1899de289a04d12100db370d81485cdf75e47ca"; REV17 = "70d244cc86ccca08cf5af4e1e306ecf908b1ad5e"
env = {k: v for k, v in os.environ.items() if not k.startswith("CSPEC_")}; env.update(JAX_COMPILATION_CACHE_DIR=W + "/jaxcache", JAX_PERSISTENT_CACHE_MIN_COMPILE_TIME_SECS="0", JAX_PERSISTENT_CACHE_MIN_ENTRY_SIZE_BYTES="0", PYTHONNOUSERSITE="1", PYTHONWARNINGS="ignore", TRANSFORMERS_VERBOSITY="error", HF_HUB_DISABLE_PROGRESS_BARS="1", HF_HUB_DISABLE_IMPLICIT_TOKEN="1", HF_HOME=W + "/hf", JAX_PLATFORMS="cpu" if ASKED == "cpu" else "tpu,cpu", CSPEC_SAME="all", CSPEC_ANY="1", CSPEC_DIR=LIB)
def sh(cmd, most, more={}, cwd=K):
    try: r = subprocess.run(cmd, cwd=cwd, env={**env, **more}, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=most); return r.stdout, r.returncode
    except subprocess.TimeoutExpired as e: return (e.stdout or b"").decode(errors="replace") if isinstance(e.stdout, bytes) else (e.stdout or ""), "time"
q = "import jax, sys, os, numpy; d = jax.devices(); print('CHIPLINE', d[0].platform, '|', d[0].device_kind, '|', len(d), '| jax', jax.__version__, '| numpy', numpy.__version__, '| python', sys.version.split()[0], '|', os.path.dirname(os.path.dirname(jax.__file__)))"
text, _ = sh([sys.executable, "-c", q], 300, cwd=W); line = next((l for l in text.splitlines() if l.startswith("CHIPLINE")), "CHIPLINE none | none | 0 |" + text[-300:]); CHIP = line.split(" | ")[0][9:] + " " + line.split(" | ")[1]; SITE = line.split(" | ")[-1]
RIGHT = CHIP.startswith("cpu") if ASKED == "cpu" else CHIP.startswith("tpu") and ("v6" in CHIP.lower()) == ASKED.startswith("v6")
print(line, flush=True)
if not RIGHT: print("#" * 90 + f"\n###   NOT THE CHIP THAT WAS ASKED FOR: asked {ASKED}, got {CHIP}\n" + "#" * 90, flush=True)
if ASKED != "cpu" and not CHIP.startswith("tpu"): sys.exit("no TPU: nothing is run")
ONLY = W + "/jaxonly"; os.makedirs(ONLY, exist_ok=True)      # the model runs with PyTorch 2.8.0 of its own; from the system it may see JAX and what JAX needs, nothing else (torchvision and others there belong to another PyTorch)
for n in os.listdir(SITE) if os.path.isdir(SITE) else []:
    if re.match(r"(jax|jaxlib|ml_dtypes|opt_einsum|scipy|libtpu)([-.]|$)", n) and not os.path.lexists(f"{ONLY}/{n}"): os.symlink(f"{SITE}/{n}", f"{ONLY}/{n}")
model = lambda m="0.6B", v=REV: (glob.glob(W + f"/hf/hub/models--Qwen--Qwen3-{m}/snapshots/{v}") or ["missing"])[0]
def stage(s):
    if s == "install":
        npv = re.search(r"numpy ([0-9.]+)", line).group(1)
        return ["bash", "-c", f"set -e; command -v uv || pip install -q uv; uv venv -q --python {sys.executable} {W}/venv; uv pip install -q --python {PY} torch==2.8.0+cpu --index-url https://download.pytorch.org/whl/cpu; uv pip install -q --python {PY} transformers==4.57.1 numpy=={npv}; {PY} -c \"from huggingface_hub import snapshot_download as d; d('Qwen/Qwen3-0.6B', revision='{REV}', allow_patterns=['*.json','*.safetensors','*.txt'])\"; "
            f"gcc -O3 -march=native -ffp-contract=off -frounding-math -fPIC -Dcr_powf=o_powf -c -o {LIB}/p.o cr/core-math/powf.c; g++ -O3 -march=native -ffp-contract=off -std=c++20 -DWIN=38 -fopenmp -shared -fPIC -I cr -o {LIB}/libsame.so same_cpu.cpp {LIB}/p.o; g++ -O3 -march=native -fopenmp -shared -fPIC -o {LIB}/libunit.so unit_cpu.cpp; {PY} test_allowed.py; echo INSTALLED $({PY} -c 'import torch, transformers, numpy; print(torch.__version__, transformers.__version__, numpy.__version__)')"], r"^INSTALLED 2\.8\.0\+cpu 4\.57\.1 ", 900, {}
    if s == "chip": return [sys.executable, "check_chip_jax.py", "machine_bits.txt"], r"^DONE .* self-test right ", 600, {}
    if s in ("whole", "funs"): return [sys.executable, f"test_{s}.py", LIB], WANT[s], 600, {}
    if s == "get17": return [PY, "-c", f"from huggingface_hub import snapshot_download as d; print('GOT', d('Qwen/Qwen3-1.7B', revision='{REV17}', allow_patterns=['*.json', '*.safetensors', '*.txt'])[-40:])"], r"^GOT ", 1200, {}
    k = re.fullmatch(r"(17)?text([0-7])(b?)(w?)", s); assert k, f"no such stage: {s}"; a = "2" if k[3] else "1"; m, v = ("1.7B", REV17) if k[1] else ("0.6B", REV)
    return [PY, "int_model.py", model(m, v), f"bits/qwen3-{m.lower()}{'-attention2' if a == '2' else ''}.json", a], (r"^INT_WRITE .*: SAME \| " if k[4] else r"^INT_MODEL .*: SAME 1,848 of 1,848 "), 2400, dict(TEXT=k[2], CSPEC_ATTENTION=a, JAXSITE=ONLY, WRITE="1" if k[4] else "0")
PL = "cpu" if ASKED == "cpu" else "tpu"; WANT = dict(whole=rf"^WHOLE {PL} ALL SAME \| spoilt kernels noticed 4 of 4$", funs=rf"^FUNS {PL} ALL SAME \| compared 3,889,202 / expected 3,889,202 ")
SK = O + "/too_long.json"; skip = json.load(open(SK)) if os.path.exists(SK) else []
def too_long(n): skip.append(n); json.dump(skip, open(SK, "w")); print(f"  TOO LONG on {CHIP}: {n}, more than 5 minutes; from here on by the CPU", flush=True)
for s in STAGES:
    if s == "ops":
        log = ""; good = 0; names = sh([sys.executable, "one_op.py"], 60)[0].split()
        for n in names:
            text, code = sh([sys.executable, "one_op.py", n], 300); log += text; l = [l for l in text.splitlines() if l.startswith("ONE_OP")]; print("  " + (l or text.splitlines()[-1:] or ["no output"])[0][:250], flush=True); good += code == 0 and len(l) == 1 and ": SAME" in l[0]
            if code == "time": too_long(n)
        open(f"{O}/ops.txt", "w").write(line + "\n" + log); print(f"STAGE ops: {'passed' if good == len(names) else 'NOT ALL'} | {good} of {len(names)} the same as on the CPU | too long: {', '.join(skip) or 'none'}", flush=True); continue
    t = time.time(); cmd, want, most, more = stage(s)
    while True:
        text, code = sh(cmd, most, {**more, "INT_SKIP": ",".join(skip)}); m = re.search(r"^TOO LONG (\w+)$", text, re.M)
        if not m or m.group(1) in skip: break
        too_long(m.group(1))
    open(f"{O}/{s}.txt", "w").write(line + "\n" + text); hits = [l for l in text.splitlines() if re.search(want, l)]; ok = code == 0 and len(hits) == 1
    say = (hits or [l for l in text.splitlines() if re.search("DIFFERENT|Error|GATE", l)][-1:] or text.splitlines()[-1:] or ["no output"])[0]
    print(f"STAGE {s}: {'passed' if ok else 'not finished, time limit' if code == 'time' else 'FAILED'}{'' if RIGHT else ' (NOT THE CHIP ASKED FOR)'} | on {CHIP} | {say[:260]} | {time.time() - t:.0f} s | log sha256 {hashlib.sha256(open(f'{O}/{s}.txt', 'rb').read()).hexdigest()}", flush=True)
    if s == "install" and not ok: print(text[-3000:]); sys.exit(1)
