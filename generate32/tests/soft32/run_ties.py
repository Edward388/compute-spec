"""The tie rows of ties.py through gen_softmax16 (printed code in GEN) and softmax_row, bit for bit, by kind. usage: run_ties.py ROWS.pt"""
import collections, ctypes, os, sys, torch
sys.path.insert(0, os.path.expanduser("~/lean/compute-spec/pytorch"))
os.environ["CSPEC_GENERATED32"] = os.environ.get("GEN", os.path.expanduser("~/lean/totality7/lean/generate_g")); os.environ["CSPEC_DIR"] = os.environ.get("SODIR", os.path.dirname(os.path.abspath(__file__)))
import gen_ops
ref = ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)), "libref2.so"))
d = torch.load(sys.argv[1]); comp = collections.Counter(); diff = collections.Counter(); first = None
for s, k in zip(d["rows"], d["kinds"]):
    x = torch.tensor([s], dtype=torch.float32); K = x.shape[1]
    w = gen_ops.gen_softmax16(x).view(torch.int16)
    r = torch.empty(1, K, dtype=torch.int16); ref.ref_soft(ctypes.c_void_p(x.data_ptr()), ctypes.c_void_p(r.data_ptr()), ctypes.c_int(K), ctypes.c_long(1))
    b = int((w != r).sum()); kk = k.split(",")[0]; comp[kk] += K; diff[kk] += b
    if b and first is None: j = int((w != r).nonzero()[0, 1]); first = (k, K, j, hex(int(w[0, j]) & 0xffff), hex(int(r[0, j]) & 0xffff))
for k in comp: print(f"  {k}: weights {comp[k]} differ {diff[k]}")
print(f"rows {len(d['rows'])} | weights compared {sum(comp.values())} | differ {sum(diff.values())} | first difference {first}")
