"""One whole-number kernel on the chip, at the filled-up sizes of the model: time of translation, time of computing, and the same answers as on the CPU? usage: one_op.py NAME (alone: the list)"""
import os, sys, time, numpy as np
R = np.random.default_rng(3); any32 = lambda *s: R.integers(0, 1 << 32, s, dtype=np.uint64).astype(np.uint32).view(np.int32); f32 = lambda *s: (R.standard_normal(s) * 3).astype(np.float32).view(np.int32); b16 = lambda *s: (R.standard_normal(s).astype(np.float32).view(np.uint32) >> 16).astype(np.int32)
OPS = {"mean32": lambda: [f32(64, 1024)], "dot": lambda: [b16(64, 1024), b16(1024, 1024)], "softmax": lambda: [f32(64, 64)], "exp32": lambda: [f32(65536)], "cos32": lambda: [f32(4096)], "sin32": lambda: [f32(4096)], "rsqrt32": lambda: [f32(4096) & 0x7fffffff], "mul32": lambda: [any32(65536), any32(65536)], "add32": lambda: [f32(65536), f32(65536)], "to16": lambda: [any32(65536)]}
if len(sys.argv) < 2: print(" ".join(OPS)); sys.exit()
import jax, jax.numpy as jnp, whole
n = sys.argv[1]; a = OPS[n](); f = getattr(whole, n); C = [0.0, 0]
def heard(e, s, **k):
    if "/compile/" in e: C[0] += s; C[1] += "backend_compile" in e
jax.monitoring.register_event_duration_secs_listener(heard); d = jax.devices()[0]; print("START", n, d.device_kind, flush=True); T = []
for i in range(3): t, c = time.time(), C[0]; r = np.asarray(f(*[jax.device_put(x, d) for x in a])); T.append(time.time() - t - (C[0] - c))
p, s = C[1], C[0]
with jax.default_device(jax.local_devices(backend="cpu")[0]): w = np.asarray(f(*[jnp.asarray(x) for x in a]))
b = int((r != w).sum()); print(f"ONE_OP {n} on {d.device_kind}: {'SAME' if b == 0 and r.size == w.size else 'DIFFERENT'} | compared {r.size:,} | different {b} | programs {p} | translating {s:.1f} s | computing {min(T):.3f} s"); sys.exit(b != 0)
