"""Chip side of the layer kit. usage: layers_run.py <backend> <snapshot> <prefix> <out.json>   backend: jax (TPU, or CPU for practice) | mfma (AMD, our HIP kernel) | fast (NVIDIA, _int_mm + join) | torch (fv2.linear)
Weights are prepared on the host (torch on the CPU, fv2.wscale) and their hash checked against the CPU's; the inputs come from <prefix>_x.npz; every linear layer's output hash is
compared with <prefix>_refs.json. Spoilt ways (integer only, decide the verdict): layer 0 q_proj with the weight scale k + 1, with one output plus 1, with two output rows swapped: must differ.
Prints compared / expected / different; a short run is a FAIL. On a difference the chip's output of that layer is saved next to out.json."""
import sys, os, json, time, hashlib, numpy as np, torch
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.environ.get("STAGE3", os.path.join(HERE, ".."))); sys.path.insert(0, HERE); sys.path.insert(1, os.path.join(HERE, "..", "..", "pytorch"))      # hip.py, for the AMD kernel
import fv2
from safetensors import safe_open
be, snap, prefix, outp = sys.argv[1:5]; X = np.load(prefix + "_x.npz"); REF = json.load(open(prefix + "_refs.json"))
W = {}
for f in sorted(os.listdir(snap)):
    if f.endswith(".safetensors"):
        with safe_open(os.path.join(snap, f), "pt") as s:
            for k in s.keys():
                if ".layers." in k and k.endswith("_proj.weight"): W[k] = s.get_tensor(k)
def prep(w):
    s, qw, bw = fv2.wscale(w); f, p = torch.frexp(s.double())
    a = (qw.to(torch.int8).numpy(), torch.round(f * 256).to(torch.int32).numpy(), (p - 8).to(torch.int32).numpy(), bw.numpy().astype(np.uint8)); h = hashlib.sha256()
    for t in a: h.update(np.ascontiguousarray(t).tobytes())
    return a, h.hexdigest()
if be == "jax":
    import jax, jax.numpy as jnp, fv2_tpu as F; dev = f"{jax.devices()[0].platform} {getattr(jax.devices()[0], 'device_kind', '?')} jax {jax.__version__}"; LIN = jax.jit(F.linear)
    def run(x16, a, w, k_add=0): qw, ms, k, bw = a; return np.asarray(LIN(jnp.asarray(x16.astype(np.int32)), jnp.asarray(qw), jnp.asarray(ms), jnp.asarray(k + k_add), jnp.asarray(bw.astype(bool)))).astype(np.uint16)
else:
    import fv2fast, fv2_mfma
    dv = "cuda" if be in ("mfma", "fast") else "cpu"      # fastcpu: fv2fast on the CPU (practice)
    dev = f"{torch.cuda.get_device_name(0) if dv == 'cuda' else 'cpu'} torch {torch.__version__}"
    if be == "mfma": fv2_mfma.load_kernel(("FV2_LDSB", "FV2_PREFETCH"))
    def run(x16, a, w, k_add=0):
        x = torch.from_numpy(x16.view(np.int16).copy()).view(torch.bfloat16).to(dv)
        if be == "torch":
            o = fv2.linear(x, w.to(dv)) if not k_add else None
            if k_add: s, qw, bw = fv2.wscale(w); raise SystemExit("k_add only on kernels")
            return o.cpu().view(torch.int16).numpy().view(np.uint16)
        pw = (fv2_mfma.Prepared if be == "mfma" else fv2fast.Prepared)(w)      # fast and fastcpu: fv2fast; pw = pw.to(dv) if hasattr(pw, "to") else pw
        for n in ("qT", "ms", "k", "bad", "Wp"):
            if hasattr(pw, n): setattr(pw, n, getattr(pw, n).to(dv))
        if k_add: pw.k = pw.k + k_add
        o = (fv2_mfma.linear if be == "mfma" else fv2fast.linear)(x, pw); torch.cuda.synchronize() if dv == "cuda" else None
        return o.cpu().view(torch.int16).numpy().view(np.uint16)
print("DEVICE", dev, "| model", REF["model"], "| tokens", REF["tokens"], flush=True)
R = {"device": dev, "model": REF["model"], "backend": be, "linear": {}, "parts": []}; bad = 0
def rec(name, compared, expected, different, must_differ=False):
    global bad; ok = compared == expected and expected > 0 and ((different > 0) if must_differ else (different == 0)); bad += not ok
    R["parts"].append({"part": name, "compared": compared, "expected": expected, "different": different, "spoilt": must_differ, "pass": ok})
    print(f"{name}: compared {compared}, expected {expected}, different {different}{' (a spoilt way: must differ)' if must_differ else ''} | {'PASS' if ok else 'FAIL'}", flush=True)
t0 = time.time(); nl = len(REF["linear"]); cmp = dout = dw = 0; allh = hashlib.sha256()
for key, r in REF["linear"].items():
    i, nm = key.split(".", 1); w = W[f"model.layers.{i}.{nm}.weight"]; a, wh = prep(w); o = run(X[r["src"]], a, w)
    h = hashlib.sha256(o.tobytes()).hexdigest(); allh.update(r["out"].encode()); cmp += 1; dw += wh != r["weights"]; same = h == r["out"] and list(o.shape) == r["shape"]; dout += not same
    R["linear"][key] = {"out": h, "same": same, "weights_same": wh == r["weights"]}
    if not same: np.save(f"{outp}.{key}.npy", o); print(f"   DIFFERENT at {key}: chip {h[:16]} CPU {r['out'][:16]}", flush=True)
    if key.endswith("down_proj"): print(f"   layer {i}: {'same' if all(R['linear'][f'{i}.{n}']['same'] for n in ('self_attn.q_proj','self_attn.k_proj','self_attn.v_proj','self_attn.o_proj','mlp.gate_proj','mlp.up_proj','mlp.down_proj')) else 'DIFFERENT'} ({time.time() - t0:.0f} s)", flush=True)
rec(f"prepared weights of {nl} linear layers, hash against the CPU's", cmp, nl, dw)
rec(f"outputs of {nl} linear layers ({REF['layers']} layers x 7), hash against the CPU's, one by one", cmp, nl, dout)
k0 = next(iter(REF["linear"])); r0 = REF["linear"][k0]; w0 = W[f"model.layers.{k0.split('.', 1)[0]}.{k0.split('.', 1)[1]}.weight"]; a0, _ = prep(w0)
if be != "torch": rec("spoilt: weight scale k + 1 (layer 0 q_proj)", 1, 1, int(hashlib.sha256(run(X[r0["src"]], a0, w0, 1).tobytes()).hexdigest() != r0["out"]), True)
o = run(X[r0["src"]], a0, w0); o1 = o.copy(); o1.flat[0] ^= 1; rec("spoilt: one output with its last bit changed", 1, 1, int(hashlib.sha256(o1.tobytes()).hexdigest() != r0["out"]), True)
o2 = o[[1, 0] + list(range(2, o.shape[0]))]; rec("spoilt: two output rows swapped", 1, 1, int(hashlib.sha256(np.ascontiguousarray(o2).tobytes()).hexdigest() != r0["out"]), True)
R["pass"] = bad == 0; json.dump(R, open(outp, "w"), indent=0)
print(f"LAYERS RESULT {REF['model']} on {dev}: linear layers {cmp} of {nl}, outputs different {dout}, weights different {dw} | parts failed {bad} | {'PASS' if bad == 0 else 'FAIL'} ({time.time() - t0:.0f} s)")
sys.exit(1 if bad else 0)
