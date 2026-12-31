"""Each joined kernel (joined.py) by itself against the single operations. usage: test_joined.py MODEL
The single operations compute a token of a real text; what each of them gave is kept. Every joined kernel then gets as input what the SINGLE operations gave, never the output of another joined kernel, and only its own output is compared. Spoilt: one bit of an input is changed before kernel 1 of layer 0; it has to be noticed. Time: the same launch 200 times in a row."""
import collections, sys, time, torch, cspec, same, replay, joined
from transformers import AutoModelForCausalLM, AutoTokenizer
from transformers.cache_utils import DynamicCache
name = sys.argv[1]; S = name[-4:]; now = [None]; R = {}; s0, a0 = same.softmax16, same.attention
def soft(s): w = s0(s); R[now[0], "4 scores"], R[now[0], "5 softmax"] = s.clone(), w.clone(); return w
def att(q, k, v, *a, **kw): o = a0(q, k, v, *a, **kw); R[now[0], "query"] = q.clone().flatten(); R[now[0], "6 softmax x V"] = o.clone().flatten(); return o
same.softmax16, same.attention = soft, att; lib = cspec.install(); tok = AutoTokenizer.from_pretrained(name); m = AutoModelForCausalLM.from_pretrained(name, dtype=torch.bfloat16).cuda().eval(); L = m.model.layers
b16 = lambda t: t.contiguous().view(torch.int16) if t.element_size() == 2 else t.contiguous().view(torch.int32)
keep = lambda k: (lambda q, i, o: R.__setitem__((now[0], k), o.detach().clone().flatten()))
for i, l in enumerate(L):
    l.register_forward_pre_hook(lambda q, a, i=i: now.__setitem__(0, i))
    for k, q in (("1 norm", l.input_layernorm), ("q", l.self_attn.q_proj), ("k", l.self_attn.k_proj), ("v", l.self_attn.v_proj), ("o", l.self_attn.o_proj), ("8 norm", l.post_attention_layernorm), ("down", l.mlp.down_proj)): q.register_forward_hook(keep(k))
    l.post_attention_layernorm.register_forward_pre_hook(lambda q, a, i=i: R.__setitem__((i, "7 output layer, add"), a[0].clone().flatten())); l.mlp.down_proj.register_forward_pre_hook(lambda q, a, i=i: R.__setitem__((i, "9 gate, up, silu, product"), a[0].clone().flatten())); l.register_forward_hook(lambda q, a, o, i=i: R.__setitem__((i, "10 down, add"), (o[0] if isinstance(o, tuple) else o).clone().flatten()))
m.model.norm.register_forward_hook(lambda q, a, o: R.__setitem__((-1, "last norm"), o.clone().flatten())); m.lm_head.register_forward_hook(lambda q, a, o: R.__setitem__((-1, "last layer"), o.clone().flatten()))
text = "The museum is closed on Mondays, but the garden stays open until sunset. A train leaves at 9:40 and arrives at 13:05; it stops for 12 minutes on the way and the distance is 287 km."
D = collections.defaultdict(lambda: [0, 0, None]); W = {}
with torch.no_grad():
    for used, spoil in ((1, 0), (20, 0), (20, 1), (47, 0)):
        x = tok(text, return_tensors="pt")["input_ids"].cuda()[:, :used + 1]; c = DynamicCache(config=m.config); m(input_ids=x[:, :used], past_key_values=c, use_cache=True); room = replay.Room(c.layers, 64); room.move_in(c, used); R.clear()
        m(input_ids=x[:, used:], past_key_values=c, use_cache=True); d = x.device; at = torch.tensor([used], device=d); mask = torch.zeros(1, 1, 1, 64, dtype=torch.bool, device=d); mask[..., :used + 1] = True; n = used + 1; H, G = m.config.num_attention_heads, m.config.num_key_value_heads
        def look(i, k, *o):
            if k.startswith("2"): want = [torch.cat([R[i, z] for z in "qkv"])]
            elif k.startswith("3"): kk, vv = c.layers[i].keys, c.layers[i].values; want = [R[i, "query"], kk, vv, vv.transpose(2, 3)]; o = [o[0], o[1][:, :, :n], o[2][:, :, :n], o[3][..., :n]]
            elif k[0] in "45": want = [R[i, k].view(H, n)]; o = [o[0][:, :n]]
            else: want = [R[i, k]]
            e = D["spoilt" if spoil else k]
            for a, b in zip(o, want):
                q = b16(a.reshape(b.shape)) != b16(b); e[0] += q.numel(); s = int(q.sum()); e[1] += s
                if s and e[2] is None: j = int(q.flatten().nonzero()[0]); e[2] = f"layer {i}, {k}, {used} places in use before, place {j}: joined {b16(a.reshape(b.shape)).flatten()[j].item() & 0xffffffff:x}, single {b16(b).flatten()[j].item() & 0xffffffff:x}"
                if not spoil: a.copy_(b.view(a.shape))      # the next kernel gets the numbers of the single operations
        joined.LOOK = look
        if spoil: keep_w = L[0].input_layernorm.weight.clone(); b16(L[0].input_layernorm.weight.data)[5] ^= 1
        joined.token(m, room, x[:, used:], at[None], mask, at)
        if spoil: L[0].input_layernorm.weight.data.copy_(keep_w)
    joined.LOOK = None; r0 = joined.run; done = {}
    def timed(k, args, blocks, threads):
        w = f"{k}, {blocks} places of {threads} threads"
        if len(done) < 14 and w not in done: r0(k, args, blocks, threads); torch.cuda.synchronize(); t = time.perf_counter(); [r0(k, args, blocks, threads) for _ in range(200)]; torch.cuda.synchronize(); done[w] = (time.perf_counter() - t) / 200
        r0(k, args, blocks, threads)
    joined.run = timed; joined.token(m, room, x[:, used:], at[None], mask, at); joined.run = r0
bad = 0
for k in sorted(D, key=lambda k: (k == "spoilt", k[:4] == "last", int(k.split()[0]) if k[0].isdigit() else 99)): a, b, w = D[k]; ok = a > 0 and (b > 0 if k == "spoilt" else b == 0); bad += not ok; print(f"JOINED {S} {k}: compared {a:,} different {b:,} | {'PASS' if ok else 'FAIL'}{'' if w is None else ' | first: ' + w}")
# 13 = "1 norm" ... "10 down, add" (10), last norm, last layer, spoilt. With the norms inside the kernels after them, "1 norm" and "8 norm" leave no output: 11. Kernels 2 and 9 then get the numbers before the norm
bad += len(D) != (11 if joined.NORM_IN and m.config.hidden_size <= 2048 else 13)
for k, v in done.items(): print(f"JOINED {S} time {k}: {1000 * v:.4f} ms")
print("JOINED ALL PASSED" if not bad else "JOINED FAILED"); sys.exit(bad > 0)
