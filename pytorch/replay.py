"""One new token as ONE call: the work of the GPU for a token is recorded once (torch.cuda.graph, CUDA graphs) and then played again, so that Python does not hand over some 1,700 kernels for every token.
Recording changes no calculation: the same kernels run with the same arguments. What changes is the shape: the cache of keys and values has a fixed length (room), what is not used yet is masked; masked places get weight 0, and an exact sum does not change when products with 0 are added.
The program stays as it is: install(model) puts itself in front of model.forward and takes only a single new token of a single text with an ordinary DynamicCache; everything else goes to the model as before.
The idea is that of the CUDA graphs in vLLM and SGLang (Apache-2.0) and of the static cache in gpt-fast (BSD-3-Clause) and transformers; no code taken over. It works for ordinary PyTorch in the same way.
install(model, loop=True) goes one step further, for generate() of transformers with the most likely token, one text: the choice of the token, the next input and the next position are recorded too, so the GPU does not wait for Python between two tokens. Only the number of the token comes back; while the program looks at it, the GPU is already at the next one. If the text ends there, that one step is thrown away.
Anything else that generate() is asked for (sampling, several texts, other criteria for the end, other processors) goes the way of transformers. The loop is the same for ordinary PyTorch: it is no merit of our kernels.
Not covered: weights put in the place of others after the recording (new addresses): call install again."""
import functools, time, torch, weakref
from transformers.cache_utils import DynamicCache
from transformers.modeling_outputs import CausalLMOutputWithPast
JOIN = True      # models that joined.py knows: many operations in one kernel
SAID = dict(recorded=0, played=0, passed_on=0, moved_in=0, moved_out=0, seconds=0.0)
class Room:
    """What the model sees as its cache while it is recorded: a fixed length, one place written at a time."""
    is_compileable = False
    def __init__(s, layers, size):
        z = lambda t: torch.zeros(*t.shape[:2], size, t.shape[3], dtype=t.dtype, device=t.device); s.K, s.V, s.size, s.at, s.owner = [z(l.keys) for l in layers], [z(l.values) for l in layers], size, None, None; s.shown = None; s.Vt = [torch.zeros(*v.shape[:2], v.shape[3], size, dtype=v.dtype, device=v.device) for v in s.V]
    def update(s, k, v, i, kw=None): s.K[i].index_copy_(2, s.at, k); s.V[i].index_copy_(2, s.at, v); return s.K[i], s.V[i]
    def get_seq_length(s, i=0): return 0
    def holds(s, layers): return s.shown is not None and len(layers) == len(s.shown) and all(l.keys is a and l.values is b for l, (a, b) in zip(layers, s.shown))
    def move_in(s, cache, n):
        SAID["moved_in"] += 1; layers = cache.layers; o = s.owner and s.owner()
        if o is not None and o is not cache and s.holds(o.layers):      # another conversation still lives here: it takes its numbers with it, otherwise they would be written over
            for l in o.layers: l.keys, l.values = l.keys.clone(), l.values.clone()
            SAID["moved_out"] += 1
        s.owner = weakref.ref(cache)
        for i, l in enumerate(layers): s.K[i][:, :, :n] = l.keys; s.V[i][:, :, :n] = l.values; s.K[i][:, :, n:] = 0; s.V[i][:, :, n:] = 0; s.Vt[i].copy_(s.V[i].transpose(2, 3))
    def show(s, layers, n):      # the program's cache now shows the first n places of the room
        s.shown = [(a[:, :, :n], b[:, :, :n]) for a, b in zip(s.K, s.V)]
        for l, (a, b) in zip(layers, s.shown): l.keys, l.values = a, b
class Record:
    def __init__(s, inner, layers, size, dev, pool, model=None, comp=False, loop=False):
        t = time.perf_counter(); s.room = Room(layers, size); s.ids, s.pid = [torch.zeros(1, 1, dtype=torch.long, device=dev) for _ in "ab"]; s.at = s.room.at = torch.zeros(1, dtype=torch.long, device=dev); s.mask = torch.zeros(1, 1, 1, size, dtype=torch.bool, device=dev); s.mask[..., 0] = True
        f = lambda: inner(input_ids=s.ids, attention_mask={"full_attention": s.mask}, position_ids=s.pid, past_key_values=s.room, cache_position=s.at, use_cache=True).logits
        if model is not None:
            import joined; f = lambda: joined.token(model, s.room, s.ids, s.pid, s.mask, s.at); SAID["joined"] = SAID.get("joined", 0) + 1
        if comp: f = torch.compile(f, mode="default"); [f() for _ in range(2)]      # for the comparison only: ordinary PyTorch, compiled first, then recorded
        if loop:
            s.no = torch.arange(size, device=dev)[None, None, None]; s.tok = torch.zeros(1, dtype=torch.long, device=dev); one = f
            def f():      # the token, then everything that the next play reads
                o = one(); torch.argmax(o[:, -1], dim=-1, out=s.tok); s.ids.copy_(s.tok[None]); s.at.add_(1); s.pid.add_(1); torch.le(s.no, s.at, out=s.mask); return o
        for _ in range(2): f()      # everything that is made once is made here
        s.g = torch.cuda.CUDAGraph()
        with torch.cuda.graph(s.g, pool=pool): s.out = f()
        torch.cuda.synchronize(); SAID["recorded"] += 1; SAID["seconds"] += time.perf_counter() - t
class Turn:
    """The loop of generate() for one text and the most likely token, around plays that need nothing from Python."""
    def __init__(s, model, record): s.model, s.record, s.records = model, record, {}
    def fits(s, ids, proc, crit, cfg, kw, sync):
        from transformers.generation.stopping_criteria import EosTokenCriteria, MaxLengthCriteria
        m = kw.get("attention_mask"); known = {"attention_mask", "past_key_values", "use_cache", "cache_position", "logits_to_keep"}; c = kw.get("past_key_values")
        return ids.shape[0] == 1 and ids.device.type == "cuda" and not len(proc) and all(type(c) in (EosTokenCriteria, MaxLengthCriteria) for c in crit) and any(type(c) is MaxLengthCriteria for c in crit) and not (cfg.do_sample or cfg.output_scores or cfg.output_attentions or cfg.output_hidden_states or sync or cfg.prefill_chunk_size is not None) and set(kw) <= known and type(c) is DynamicCache and c.get_seq_length() == 0 and not torch.is_grad_enabled() and (m is None or (m.shape == ids.shape and bool(m.all())))
    def run(s, ids, crit, cfg, streamer, kw):
        from transformers.generation.utils import GenerateDecoderOnlyOutput
        m, c, dev = s.model, kw["past_key_values"], ids.device; end, top = set(), 1 << 60
        for q in crit:
            if hasattr(q, "eos_token_id"): end |= set(q.eos_token_id.tolist())
            else: top = min(top, q.max_length)
        n = ids.shape[1]; kw = m._get_initial_cache_position(n, dev, dict(kw)); o = m(**m.prepare_inputs_for_generation(ids, **kw), return_dict=True).logits[:, -1]; keep = [o.to(torch.float32, copy=True)] if cfg.output_logits and cfg.return_dict_in_generate else None
        new = [int(o.argmax(-1))]; streamer and streamer.put(torch.tensor(new)); r = None; host = [torch.zeros(1, dtype=torch.long, pin_memory=True) for _ in "ab"]; ev = [torch.cuda.Event() for _ in "ab"]; sent = 0      # sent: plays handed over; new: tokens known here
        def send():      # play for the token at place n + sent
            nonlocal r, sent
            at = n + sent; size = 64
            while size < at + 1: size *= 2
            q = s.records.get(size)
            if q is None: q = s.records[size] = s.record(c.layers, size, dev)
            if q is not r or not sent:
                if r is not None: r.room.show(c.layers, at)
                q.room.move_in(c, at); q.ids.fill_(new[0]) if r is None else q.ids.copy_(r.ids); q.at.fill_(at); q.pid.fill_(at); torch.le(q.no, q.at, out=q.mask); r = q
            r.g.replay(); SAID["played"] += 1
            if keep is not None: keep.append(r.out[:, -1].to(torch.float32, copy=True))
            h = sent % 2; host[h].copy_(r.tok, non_blocking=True); ev[h].record(); sent += 1
        while new[-1] not in end and n + len(new) < top:
            while sent < len(new) + 1 and n + sent + 1 < top: send()      # one ahead
            h = (len(new) - 1) % 2
            while not ev[h].query(): pass
            new.append(int(host[h])); streamer and streamer.put(torch.tensor(new[-1:]))
        if r is not None: r.room.show(c.layers, n + len(new) - 1); SAID["thrown_away"] = SAID.get("thrown_away", 0) + sent - len(new) + 1; SAID["played"] -= sent - len(new) + 1
        streamer and streamer.end(); SAID["loops"] = SAID.get("loops", 0) + 1; seq = torch.cat([ids, torch.tensor([new], device=dev)], 1)
        return GenerateDecoderOnlyOutput(sequences=seq, logits=tuple(keep[:len(new)]) if keep is not None else None, past_key_values=c) if cfg.return_dict_in_generate else seq
def turn_in(model):      # generate() takes _sample from the class; ours looks whether this very model has a Turn
    k = type(model)
    if "_before_turn" in k.__dict__: return
    old = k._sample; k._before_turn = old
    @functools.wraps(old)
    def _sample(self, input_ids, logits_processor, stopping_criteria, generation_config, synced_gpus=False, streamer=None, **kw):
        u = self.__dict__.get("_turn")
        if u is None or not u.fits(input_ids, logits_processor, stopping_criteria, generation_config, kw, synced_gpus): return old(self, input_ids, logits_processor, stopping_criteria, generation_config, synced_gpus=synced_gpus, streamer=streamer, **kw)
        return u.run(input_ids, stopping_criteria, generation_config, streamer, kw)
    k._sample = _sample
def install(model, first=64, join=None, comp=False, loop=False):
    def ours():
        if not (JOIN if join is None else join): return False
        import joined; return joined.fits_model(model)
    inner = model.__dict__.get("_before_replay") or model.forward; model.__dict__["_before_replay"] = inner; records = {}; pool = []
    @functools.wraps(inner)
    def forward(*a, **k):
        i, c, m, p = k.get("input_ids"), k.get("past_key_values"), k.get("attention_mask"), k.get("position_ids"); layers = getattr(c, "layers", None)
        ok = not a and i is not None and i.shape == (1, 1) and i.device.type == "cuda" and type(c) is DynamicCache and layers and layers[0].is_initialized and not torch.is_grad_enabled() and k.get("labels") is None and k.get("inputs_embeds") is None and not k.get("output_attentions") and not k.get("output_hidden_states") and k.get("use_cache", True) and (m is None or m.dim() == 2) and k.get("return_dict") is not False
        n = layers[0].keys.shape[2] if ok else 0
        if not ok or n < 1 or (m is not None and m.shape[1] != n + 1): SAID["passed_on"] += 1; return inner(*a, **k)
        size = first
        while size < n + 1: size *= 2
        r = records.get(size)
        if r is None: pool or pool.append(torch.cuda.graph_pool_handle()); r = records[size] = Record(inner, layers, size, i.device, pool[0], model if ours() else None, comp)
        if not r.room.holds(layers): r.room.move_in(c, n)
        r.ids.copy_(i); r.at.fill_(n); r.pid.copy_(p) if p is not None else r.pid.fill_(n)
        r.mask.fill_(False); r.mask[0, 0, 0, :n + 1] = True if m is None else m[0].bool()
        r.g.replay(); r.room.show(layers, n + 1); SAID["played"] += 1; return CausalLMOutputWithPast(logits=r.out.clone(), past_key_values=c)
    model.forward = forward
    if loop:
        def record(layers, size, dev): pool or pool.append(torch.cuda.graph_pool_handle()); return Record(inner, layers, size, dev, pool[0], model if ours() else None, comp, True)
        turn_in(model); u = model.__dict__["_turn"] = Turn(model, record); return u.records
    return records
def remove(model):
    model.__dict__.pop("_turn", None)
    if "_before_replay" in model.__dict__: model.__dict__.pop("_before_replay"); model.__dict__.pop("forward", None)
