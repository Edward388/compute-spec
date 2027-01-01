"""Does your chip give the same bits? One command:
    python check_chip.py              short: Qwen3-0.6B, 1 prompt
    python check_chip.py full         the whole comparison: 8 prompts
Options: --model 0.6B|1.7B   --device cpu|cuda (AMD cards are called cuda by PyTorch too)   --unit (the integer model of the circuit instead of fp64 first; same bits, slower)
         --flip N (changes the last bit of one number that operation N computed: must give DIFFERENT, first at N)
         --plain (ordinary PyTorch, to see the difference)   --model-dir DIR (files you already have; they are checked all the same)
The first line of the output is the result: "SAME: 14,777 of 14,777" or "DIFFERENT: first at operation N (name)". What it does on the way goes to the error stream.
It downloads the model from Hugging Face at a fixed version and checks the hash of every file. Before every run it tests itself: with one hash changed, with nothing to compare, with too little to compare, the answer must not be SAME; otherwise it stops. Exit code 0 only for SAME."""
import argparse, hashlib, json, os, platform, subprocess, sys, tempfile, time
HERE = os.path.dirname(os.path.abspath(__file__)); say = lambda *a: print(*a, file=sys.stderr, flush=True)
TORCH, TRANSFORMERS = "2.8.0", "4.57.1"
def stop(why): print("NOT RUN: " + why); sys.exit(2)
def file_hash(f, want):
    """SHA-256 for the large files, the name git gives a file (SHA-1) for the small ones: as Hugging Face lists them"""
    h = hashlib.sha256() if len(want) == 64 else hashlib.sha1(b"blob %d\0" % os.path.getsize(f))
    with open(f, "rb") as g:
        for b in iter(lambda: g.read(1 << 24), b""): h.update(b)
    return h.hexdigest()
def tensor_hash(t):
    """of all bits of a tensor; bits.py uses this one"""
    import torch
    return hashlib.sha256(t.detach().cpu().contiguous().reshape(-1).view(torch.uint8).numpy().tobytes()).hexdigest()[:16]
def compare(ref, got, prompts, expected):
    """ref, got: the files bits.py writes. expected: how many operations and steps there have to be. Returns the first line and the numbers behind it."""
    keep = lambda o: o[0] == "model made" or int(o[0].split()[1].rstrip(":")) < prompts
    a = [tuple(o) for o in ref["ops"] if keep(o)]; n = sum(len(t) for t in ref["texts"][:prompts]); sa, ta = ref["steps"][:n], ref["texts"][:prompts]; b = [tuple(o) for o in got["ops"]]; sb = got["steps"]
    k = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), None); eq = sum(x == y for x, y in zip(a, b)); s = sum(x == y for x, y in zip(sa, sb))
    if k is None and len(a) != len(b): k = min(len(a), len(b))
    if (len(a), len(sa)) != tuple(expected): line = f"NOT RUN: the reference has {len(a):,} operations and {len(sa):,} steps, expected {expected[0]:,} and {expected[1]:,}"
    elif k is not None:
        name = " / ".join(dict.fromkeys(f"{z[k][0]}, {z[k][1]}" for z in (a, b) if k < len(z))); line = f"DIFFERENT: first at operation {k:,} ({name})"
    elif s != len(sa) or len(sb) != len(sa) or ta != got["texts"]: line = f"DIFFERENT: all operations of the prompts are the same, the scores of the generation are not (first at step {next((i for i, (x, y) in enumerate(zip(sa, sb)) if x != y), min(len(sa), len(sb))):,})"
    elif eq == expected[0] and s == expected[1]: line = f"SAME: {eq:,} of {len(a):,}"
    else: line = f"NOT RUN: compared {eq:,} operations and {s:,} steps, expected {expected[0]:,} and {expected[1]:,}"
    return line, f"operations the same {eq:,} of {len(a):,} (yours: {len(b):,}) | steps of the generation with the same scores {s:,} of {len(sa):,} (yours: {len(sb):,}) | texts the same {sum(x == y for x, y in zip(ta, got['texts']))} of {len(ta)}"
def test_itself(path, prompts, expected):
    """The comparison must be able to fail. The reference is read from the file again for each side, so that the two share nothing."""
    import torch
    def pair():
        ref, own = json.load(open(path)), json.load(open(path)); n = sum(len(t) for t in own["texts"][:prompts])
        own["ops"] = [o for o in own["ops"] if o[0] == "model made" or int(o[0].split()[1].rstrip(":")) < prompts]; own["steps"], own["texts"] = own["steps"][:n], own["texts"][:prompts]; return ref, own
    def says(change):
        ref, own = pair(); change(own); return compare(ref, own, prompts, expected)[0]
    def other(l, i, j=None):
        if j is None: l[i] = ("0" if l[i][0] != "0" else "1") + l[i][1:]
        else: other(l[i], j)
    mid = expected[0] // 2; bad = []
    if not says(lambda g: None).startswith("SAME"): bad.append("the reference against itself is not SAME")
    if not says(lambda g: other(g["ops"], mid, 2)).startswith(f"DIFFERENT: first at operation {mid:,} "): bad.append("a changed hash was not found")
    if not says(lambda g: other(g["steps"], -1)).startswith("DIFFERENT"): bad.append("a changed step was not found")
    if says(lambda g: g.update(ops=[], steps=[], texts=[])).startswith("SAME"): bad.append("nothing compared gives SAME")
    if says(lambda g: g["ops"].pop()).startswith("SAME"): bad.append("one operation too few gives SAME")
    ref, own = pair(); ref.update(ops=[], steps=[], texts=[]); own.update(ops=[], steps=[], texts=[])
    if compare(ref, own, prompts, expected)[0].startswith("SAME"): bad.append("an empty reference gives SAME")
    x = torch.arange(1000, dtype=torch.float32).to(torch.bfloat16); y = x.clone(); y.view(torch.int16)[-1] ^= 1
    if tensor_hash(x) == tensor_hash(y) or tensor_hash(x) != tensor_hash(x.clone()): bad.append("the hash does not see the last bit")
    if bad: stop("the test of this program itself failed: " + "; ".join(bad))
    say("self-test: 7 of 7 right (one changed hash, one changed step, nothing, too little and an empty reference are not SAME)")
def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter); p.add_argument("what", nargs="?", default="short", choices=["short", "full"]); p.add_argument("--model", default="0.6B", choices=["0.6B", "1.7B"])
    p.add_argument("--device", choices=["cpu", "cuda"]); p.add_argument("--unit", action="store_true"); p.add_argument("--generated32", metavar="DIR", help="mul, add, fp32 -> bf16 and bmm on the CPU by the C printed from One/G/Ops.lean (DIR/answer32_*.c)"); p.add_argument("--generated", metavar="DIR", help="every bf16 product on the CPU by the printed generate/answer.c found in DIR"); p.add_argument("--plain", action="store_true"); p.add_argument("--flip", type=int); p.add_argument("--attention", default="1", choices=["1", "2"], help="2: the scores of the attention rounded once to fp32 instead of bf16; it has a reference of its own"); p.add_argument("--save", help="keep the hashes of this run in this file (nothing about the machine but its processor's name)"); p.add_argument("--model-dir"); p.add_argument("--any-version", action="store_true", help="go on with other versions of PyTorch or transformers"); a = p.parse_args(); t0 = time.time()
    try: import torch, transformers
    except ImportError as e: stop(f"{e}. pip install torch=={TORCH} transformers=={TRANSFORMERS}")
    have = (torch.__version__.split("+")[0], transformers.__version__)
    if have != (TORCH, TRANSFORMERS) and not a.any_version: stop(f"PyTorch {have[0]} and transformers {have[1]} are here, the reference was made with {TORCH} and {TRANSFORMERS}. Another version may call other operations. --any-version goes on")
    dev = a.device or ("cuda" if torch.cuda.is_available() else "cpu")
    if dev == "cuda" and not torch.cuda.is_available(): stop("PyTorch sees no GPU")
    try: gcc = subprocess.run(["g++", "--version"], capture_output=True, text=True, check=True).stdout.splitlines()[0]
    except (OSError, subprocess.CalledProcessError): stop("g++ is needed (Linux: package g++ or build-essential)")
    M = json.load(open(f"{HERE}/models.json"))[a.model]; prompts = 1 if a.what == "short" else 8; expected = M["expected"][a.what]; ref = f"{HERE}/{M['reference']}" if a.attention == "1" else f"{HERE}/{M['reference']}".replace(".json", "-attention2.json"); test_itself(ref, prompts, expected)
    if a.model_dir: d = a.model_dir
    else:
        from huggingface_hub import snapshot_download
        say(f"model {M['repo']} at version {M['revision'][:12]} (downloaded once)"); d = snapshot_download(M["repo"], revision=M["revision"], allow_patterns=list(M["files"]))
    for f, want in M["files"].items():
        if not os.path.exists(f"{d}/{f}"): stop(f"model file {f} is missing")
        if file_hash(f"{d}/{f}", want) != want: stop(f"model file {f} is not the one the reference was made with")
    say(f"{len(M['files'])} model files: hashes right")
    with tempfile.TemporaryDirectory() as tmp:
        env = {k: v for k, v in os.environ.items() if not k.startswith("CSPEC_") and k != "PLAIN"}; env.update(CSPEC_DIR=tmp, CSPEC_ATTENTION=a.attention, BITS_PROMPTS=str(prompts), PYTHONDONTWRITEBYTECODE="1", TRANSFORMERS_VERBOSITY="error")
        env.update({"PLAIN": "1"} if a.plain else {"CSPEC_SAME": "all", "CSPEC_ANY": "1", **({} if a.unit else {"CSPEC_GENERATED": os.path.abspath(a.generated)} if a.generated else {"CSPEC_FAST": "1"})}); env.update({} if a.flip is None else {"BITS_FLIP": str(a.flip)}); t1 = time.time()
        if a.generated32: env["CSPEC_GENERATED32"] = os.path.abspath(a.generated32)
        r = subprocess.run([sys.executable, f"{HERE}/bits.py", d, dev, f"{tmp}/got.json"], env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True); say(r.stdout)
        if r.returncode: say(r.stderr[-6000:]); stop("the run ended with an error, see above")
        got = json.load(open(f"{tmp}/got.json"))
        if a.save: json.dump(got, open(a.save, "w"))
    line, more = compare(json.load(open(ref)), got, prompts, expected); drv = ""
    if dev == "cuda":
        chip = torch.cuda.get_device_name(); q = ["rocm-smi", "--showdriverversion"] if torch.version.hip else ["nvidia-smi", "--query-gpu=driver_version", "--format=csv,noheader"]
        try: drv = " ".join(subprocess.run(q, capture_output=True, text=True).stdout.replace("=", " ").split())
        except OSError: drv = "unknown"
    else: chip = got["what"].split(", ", 1)[1].split(", ")[-1]
    print(line); print(more); print(f"chip: {chip}" + (f" | driver: {drv}" if drv else "") + f" | PyTorch {torch.__version__} | {gcc}"); print(f"test: {a.what}, {M['repo']}, {'ordinary PyTorch' if a.plain else 'unit' if a.unit else 'generated answer.c' if a.generated else 'fp64 first'}{'' if a.flip is None else f', last bit of operation {a.flip} changed on purpose'} | time {time.time() - t1:.0f} s, with checking the files {time.time() - t0:.0f} s"); sys.exit(0 if line.startswith("SAME") else 1)
if __name__ == "__main__": main()
